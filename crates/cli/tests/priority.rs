//! End-to-end tests for top-level `priority` declarations.
//!
//! Every test builds its own temporary `lawpacks` registry below a temporary
//! root and runs the CLI with that root as its current directory. The conflict
//! is between rules of two imported packs, so only a declaration of a third
//! pack can adjudicate it; the certificate must record that declaration and
//! `:verify-cert` must recheck it against the loaded environment.
mod common;
use common::{stderr, stdout};

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Output;

use std_deduce_lawpack::{build_lock, LOCK_FILE};

const VERSION: &str = "0.1.0";
const PROVED: i32 = 0;
const UNRESOLVED: i32 = 1;
const ERROR: i32 = 2;

const GOAL_SPECIAL: &str = "pkg.vocab.应适用 pkg.vocab.特别法 pkg.vocab.甲案";
const GOAL_GENERAL: &str = "pkg.vocab.应适用 pkg.vocab.一般法 pkg.vocab.甲案";
const GOAL_CYCLE_A: &str = "pkg.vocab.应适用 pkg.cycle.法A pkg.vocab.甲案";

const VOCAB: &str = r#"
namespace pkg.vocab

sort pkg.vocab.规范
sort pkg.vocab.案件

pred pkg.vocab.是本案 : pkg.vocab.案件 → Prop
pred pkg.vocab.应适用 : pkg.vocab.规范 → pkg.vocab.案件 → Prop

-- One case has one applicable norm, so two applicable norms conflict.
unique pkg.vocab.应适用 1

obj pkg.vocab.一般法 : pkg.vocab.规范
obj pkg.vocab.特别法 : pkg.vocab.规范
obj pkg.vocab.甲案 : pkg.vocab.案件
"#;

const GENERAL: &str = r#"
import pkg.vocab
namespace pkg.general

rule pkg.general.适用一般法 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.vocab.一般法 c
  source text "一般法" locator "第一条"
"#;

const SPECIAL: &str = r#"
import pkg.vocab
namespace pkg.special

rule pkg.special.适用特别法 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.vocab.特别法 c
  source text "特别法" locator "第二条"
"#;

const ORDER: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法 source text "中华人民共和国立法法" locator "第九十二条" version "2023"
"#;

const CYCLE: &str = r#"
import pkg.vocab
namespace pkg.cycle

obj pkg.cycle.法A : pkg.vocab.规范
obj pkg.cycle.法B : pkg.vocab.规范
obj pkg.cycle.法C : pkg.vocab.规范

rule pkg.cycle.r1 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.cycle.法A c
  source text "甲法" locator "第一条"

rule pkg.cycle.r2 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.cycle.法B c
  source text "乙法" locator "第二条"

rule pkg.cycle.r3 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.cycle.法C c
  source text "丙法" locator "第三条"

priority pkg.cycle.r1 over pkg.cycle.r2 source text "内部裁决" locator "一"
priority pkg.cycle.r2 over pkg.cycle.r3 source text "内部裁决" locator "二"
priority pkg.cycle.r3 over pkg.cycle.r1 source text "内部裁决" locator "三"
"#;

/// The same three-node cycle, but every edge carries an instance condition.
/// The cycle filter runs on the name-level graph, so adding or removing the
/// conditions must not change the SCC: these edges still cannot decide
/// anything, and the unresolved reason stays `priority_unusable` rather than
/// a condition failure or undecided state.
const CYCLE_COND: &str = r#"
import pkg.vocab
namespace pkg.cycle

obj pkg.cycle.法A : pkg.vocab.规范
obj pkg.cycle.法B : pkg.vocab.规范
obj pkg.cycle.法C : pkg.vocab.规范

rule pkg.cycle.r1 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.cycle.法A c
  source text "甲法" locator "第一条"

rule pkg.cycle.r2 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.cycle.法B c
  source text "乙法" locator "第二条"

rule pkg.cycle.r3 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.cycle.法C c
  source text "丙法" locator "第三条"

priority pkg.cycle.r1 over pkg.cycle.r2 when (le w.c l.c)
  source text "内部裁决" locator "一"
priority pkg.cycle.r2 over pkg.cycle.r3 when (le w.c l.c)
  source text "内部裁决" locator "二"
priority pkg.cycle.r3 over pkg.cycle.r1 when (le w.c l.c)
  source text "内部裁决" locator "三"
"#;

const CROSS_PACKAGE_CLAUSE: &str = r#"
import pkg.general
namespace pkg.bad

rule pkg.bad.适用特别法 :
  params c : pkg.vocab.案件
  premise pkg.vocab.是本案 c
  conclude pkg.vocab.应适用 pkg.vocab.特别法 c
  defeated_by pkg.general.适用一般法
  source text "测试" locator "一"
"#;

// Instance-condition variant: each rule also carries an amount parameter the
// `when` comparison reads through `w.` / `l.` placeholders.
const VOCAB_COND: &str = r#"
namespace pkg.vocab

sort pkg.vocab.规范
sort pkg.vocab.案件
def pkg.vocab.金额 : Type := Int

pred pkg.vocab.是本案 : pkg.vocab.案件 → Prop
pred pkg.vocab.应适用 : pkg.vocab.规范 → pkg.vocab.案件 → Prop
pred pkg.vocab.一般金额 : pkg.vocab.案件 → pkg.vocab.金额 → Prop
pred pkg.vocab.特别金额 : pkg.vocab.案件 → pkg.vocab.金额 → Prop

unique pkg.vocab.应适用 1

obj pkg.vocab.一般法 : pkg.vocab.规范
obj pkg.vocab.特别法 : pkg.vocab.规范
obj pkg.vocab.甲案 : pkg.vocab.案件
"#;

const GENERAL_COND: &str = r#"
import pkg.vocab
namespace pkg.general

rule pkg.general.适用一般法 :
  params c : pkg.vocab.案件, a : pkg.vocab.金额
  premise pkg.vocab.是本案 c
  premise pkg.vocab.一般金额 c a
  conclude pkg.vocab.应适用 pkg.vocab.一般法 c
  source text "一般法" locator "第一条"
"#;

const SPECIAL_COND: &str = r#"
import pkg.vocab
namespace pkg.special

rule pkg.special.适用特别法 :
  params c : pkg.vocab.案件, a : pkg.vocab.金额
  premise pkg.vocab.是本案 c
  premise pkg.vocab.特别金额 c a
  conclude pkg.vocab.应适用 pkg.vocab.特别法 c
  source text "特别法" locator "第二条"
"#;

const ORDER_COND: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法 when (le l.a w.a)
  source text "中华人民共和国立法法" locator "第九十二条" version "2023"
"#;

/// Unconditional same-direction edge, declared in a second package so the
/// loader's per-package duplicate-direction gate does not reject it.
const ORDER_UNCOND: &str = r#"
import pkg.general
import pkg.special
namespace pkg.orderuncond

priority pkg.special.适用特别法 over pkg.general.适用一般法
  source text "总则" locator "第一条" version "2023"
"#;

/// A condition over the case individual, which is not an Int/Date literal:
/// the comparison cannot reduce to a boolean, so the edge is undecided.
const ORDER_UNDECIDED: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法 when (le w.c l.c)
  source text "中华人民共和国立法法" locator "第九十二条" version "2023"
"#;

/// Reverse direction: general outranks special when the general amount is no
/// greater than the special amount.
const ORDER_REVERSE: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.general.适用一般法 over pkg.special.适用特别法 when (le w.a l.a)
  source text "反向裁决" locator "第一条" version "2023"
"#;

/// Both directions declared, each with a condition that holds for the pair:
/// mutual coverage, so the conflict stays unresolved.
const ORDER_BIDIR: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法 when (le l.a w.a)
  source text "双向" locator "第一条" version "2023"
priority pkg.general.适用一般法 over pkg.special.适用特别法 when (le w.a l.a)
  source text "双向" locator "第二条" version "2023"
"#;

/// Two conjunctive clauses: one Int comparison that evaluates false, and one
/// case-individual comparison that stays undecided. A false clause must win
/// over an undecided one (false ∧ unknown = false), independent of clause
/// writing order.
const ORDER_MIXED_A: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法
  when (le l.a w.a)
  when (le w.c l.c)
  source text "混合条件" locator "第一条" version "2023"
"#;

/// The same two clauses as [`ORDER_MIXED_A`], swapped into the other order, to
/// pin the Failed-vs-Undecided classification against clause order.
const ORDER_MIXED_B: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法
  when (le w.c l.c)
  when (le l.a w.a)
  source text "混合条件" locator "第一条" version "2023"
"#;

/// Date-parameter variant: the edge compares two calendar dates.
const VOCAB_DATE: &str = r#"
namespace pkg.vocab

sort pkg.vocab.规范
sort pkg.vocab.案件

pred pkg.vocab.是本案 : pkg.vocab.案件 → Prop
pred pkg.vocab.应适用 : pkg.vocab.规范 → pkg.vocab.案件 → Prop
pred pkg.vocab.一般日期 : pkg.vocab.案件 → Date → Prop
pred pkg.vocab.特别日期 : pkg.vocab.案件 → Date → Prop

unique pkg.vocab.应适用 1

obj pkg.vocab.一般法 : pkg.vocab.规范
obj pkg.vocab.特别法 : pkg.vocab.规范
obj pkg.vocab.甲案 : pkg.vocab.案件
"#;

const GENERAL_DATE: &str = r#"
import pkg.vocab
namespace pkg.general

rule pkg.general.适用一般法 :
  params c : pkg.vocab.案件, d : Date
  premise pkg.vocab.是本案 c
  premise pkg.vocab.一般日期 c d
  conclude pkg.vocab.应适用 pkg.vocab.一般法 c
  source text "一般法" locator "第一条"
"#;

const SPECIAL_DATE: &str = r#"
import pkg.vocab
namespace pkg.special

rule pkg.special.适用特别法 :
  params c : pkg.vocab.案件, d : Date
  premise pkg.vocab.是本案 c
  premise pkg.vocab.特别日期 c d
  conclude pkg.vocab.应适用 pkg.vocab.特别法 c
  source text "特别法" locator "第二条"
"#;

const ORDER_DATE: &str = r#"
import pkg.general
import pkg.special
namespace pkg.order

priority pkg.special.适用特别法 over pkg.general.适用一般法 when (le w.d l.d)
  source text "立法法" locator "第九十二条" version "2023"
"#;

fn condition_case(temp: &TempDir, general: i64, special: i64) -> PathBuf {
    condition_case_with(
        temp,
        general,
        special,
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
        "case.std",
    )
}

fn condition_case_with(
    temp: &TempDir,
    general: i64,
    special: i64,
    imports: &[&str],
    name: &str,
) -> PathBuf {
    let import_lines = imports
        .iter()
        .map(|import| format!("import {import}"))
        .collect::<Vec<_>>()
        .join("\n");
    let text = format!(
        "{import_lines}\n\
         axiom 事实 : pkg.vocab.是本案 pkg.vocab.甲案\n  source text \"案件材料\" locator \"一\"\n\
         axiom 一般金额 : pkg.vocab.一般金额 pkg.vocab.甲案 {general}\n  source text \"卷宗\" locator \"一般\"\n\
         axiom 特别金额 : pkg.vocab.特别金额 pkg.vocab.甲案 {special}\n  source text \"卷宗\" locator \"特别\"\n"
    );
    temp.write(name, &text)
}

fn install_condition_packs(temp: &TempDir) {
    temp.package("pkg.vocab", "pkg.vocab", VOCAB_COND);
    temp.package("pkg.general", "pkg.general", GENERAL_COND);
    temp.package("pkg.special", "pkg.special", SPECIAL_COND);
}

fn install_date_packs(temp: &TempDir) {
    temp.package("pkg.vocab", "pkg.vocab", VOCAB_DATE);
    temp.package("pkg.general", "pkg.general", GENERAL_DATE);
    temp.package("pkg.special", "pkg.special", SPECIAL_DATE);
}

fn date_case(temp: &TempDir, general: &str, special: &str) -> PathBuf {
    let text = format!(
        "import pkg.vocab\nimport pkg.general\nimport pkg.special\nimport pkg.order\n\
         axiom 事实 : pkg.vocab.是本案 pkg.vocab.甲案\n  source text \"案件材料\" locator \"一\"\n\
         axiom 一般日期 : pkg.vocab.一般日期 pkg.vocab.甲案 d\"{general}\"\n  source text \"卷宗\" locator \"一般\"\n\
         axiom 特别日期 : pkg.vocab.特别日期 pkg.vocab.甲案 d\"{special}\"\n  source text \"卷宗\" locator \"特别\"\n"
    );
    temp.write("case-date.std", &text)
}

fn manifest(name: &str, namespace: &str, files: &[(&str, &str)]) -> String {
    let mut text = format!(
        "[pack]\nname = \"{name}\"\nversion = \"{VERSION}\"\n\
         jurisdiction = \"CN\"\nterritory = \"CN\"\n\
         namespace = \"{namespace}\"\n"
    );
    for (path, kind) in files {
        text.push_str("\n[[files]]\n");
        text.push_str(&format!("path = \"{path}\"\n"));
        if !kind.is_empty() {
            text.push_str(&format!("kind = \"{kind}\"\n"));
        }
    }
    text
}

struct TempDir {
    inner: common::TempDir,
}

impl TempDir {
    fn new(tag: &str) -> Self {
        Self {
            inner: common::TempDir::new(tag),
        }
    }

    fn lawpacks(&self) -> PathBuf {
        self.path.join("lawpacks")
    }

    fn write_pack(&self, name: &str, manifest: &str, files: &[(&str, &str)]) -> PathBuf {
        let dir = self.lawpacks().join(name);
        fs::create_dir_all(&dir)
            .unwrap_or_else(|error| panic!("create {}: {error}", dir.display()));
        fs::write(dir.join("lawpack.toml"), manifest)
            .unwrap_or_else(|error| panic!("write manifest: {error}"));
        for (relative, text) in files {
            let path = dir.join(relative);
            if let Some(parent) = path.parent() {
                fs::create_dir_all(parent)
                    .unwrap_or_else(|error| panic!("create {}: {error}", parent.display()));
            }
            fs::write(&path, text)
                .unwrap_or_else(|error| panic!("write {}: {error}", path.display()));
        }
        dir
    }

    fn package(&self, name: &str, namespace: &str, source: &str) -> PathBuf {
        self.write_pack(
            name,
            &manifest(name, namespace, &[("theory.std", "theory")]),
            &[("theory.std", source)],
        )
    }

    fn install_standard_packs(&self) {
        self.package("pkg.vocab", "pkg.vocab", VOCAB);
        self.package("pkg.general", "pkg.general", GENERAL);
        self.package("pkg.special", "pkg.special", SPECIAL);
    }

    fn lock(&self) {
        let root = self.lawpacks();
        let lockfile = build_lock(&root).unwrap_or_else(|errors| {
            panic!(
                "build_lock failed: {}",
                errors
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            )
        });
        lockfile
            .write(&root.join(LOCK_FILE))
            .unwrap_or_else(|error| panic!("write lock: {error}"));
    }

    fn case(&self, name: &str, imports: &[&str]) -> PathBuf {
        let mut text = String::new();
        for import in imports {
            text.push_str(&format!("import {import}\n"));
        }
        text.push_str(
            "\naxiom 事实 : pkg.vocab.是本案 pkg.vocab.甲案\n  source text \"案件材料\" locator \"一\"\n",
        );
        self.write(name, &text)
    }
}

impl std::ops::Deref for TempDir {
    type Target = common::TempDir;
    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

fn run_in(current_dir: &Path, args: &[String]) -> Output {
    common::run_in(current_dir, args)
}

fn assert_exit(output: &Output, expected: i32) {
    let code = output.status.code();
    assert_eq!(
        code,
        Some(expected),
        "expected exit {expected}, got {code:?}\nstdout:\n{}\nstderr:\n{}",
        stdout(output),
        stderr(output)
    );
}

/// `:load` prints its report before `:cert`, so the certificate is the tail
/// from the first `{` to the last `}`. The load report contains no braces.
fn certificate_json(output: &Output) -> String {
    let text = stdout(output);
    let start = text
        .find('{')
        .unwrap_or_else(|| panic!("no certificate JSON in stdout:\n{text}"));
    let end = text
        .rfind('}')
        .unwrap_or_else(|| panic!("no complete certificate JSON in stdout:\n{text}"));
    text[start..=end].to_owned()
}

fn certificate_value(output: &Output) -> serde_json::Value {
    serde_json::from_str(&certificate_json(output))
        .unwrap_or_else(|error| panic!("invalid certificate JSON: {error}\n{}", stdout(output)))
}

/// Write a certificate document below the temporary root.
fn write_certificate(temp: &TempDir, name: &str, json: &str) -> PathBuf {
    temp.write(name, json)
}

fn load_and(temp: &TempDir, case: &Path, command: &str) -> Output {
    run_in(
        temp.root(),
        &[format!(":load {}", case.display()), command.to_owned()],
    )
}

#[test]
fn a_conflict_without_a_declared_priority_is_unresolved() {
    let temp = TempDir::new("no-priority");
    temp.install_standard_packs();
    temp.lock();
    let case = temp.case("case.std", &["pkg.vocab", "pkg.general", "pkg.special"]);

    let why = load_and(&temp, &case, &format!(":why {GOAL_SPECIAL}"));
    assert_exit(&why, UNRESOLVED);
    let out = stdout(&why);
    let err = stderr(&why);
    assert!(err.is_empty(), "{err}");
    assert!(out.contains("冲突未决"), "{out}");
    assert!(
        out.contains("原因：两侧规则之间没有声明任何优先关系"),
        "{out}"
    );

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let certificate = certificate_value(&exported);
    assert_eq!(
        certificate["conflicts"].as_array().map(Vec::len),
        Some(1),
        "{certificate}"
    );
    assert_eq!(
        certificate["conflicts"][0]["resolution"],
        serde_json::json!({
            "kind": "unresolved",
            "reason": {"kind": "no_priority"},
        })
    );
    assert!(
        certificate["open_obligations"]
            .as_array()
            .expect("open_obligations is an array")
            .iter()
            .any(|obligation| obligation["kind"] == "unresolved_conflict"),
        "{certificate}"
    );

    let file = write_certificate(&temp, "no-priority.json", &certificate_json(&exported));
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, UNRESOLVED);
    let out = stdout(&verified);
    assert!(out.contains("未决冲突 1 项"), "{out}");
    assert!(out.contains("没有记录优先关系"), "{out}");
}

#[test]
fn a_declared_priority_decides_the_conflict_and_records_its_source() {
    let temp = TempDir::new("declared");
    temp.install_standard_packs();
    temp.package("pkg.order", "pkg.order", ORDER);
    temp.lock();
    let case = temp.case(
        "case.std",
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
    );

    let why = load_and(&temp, &case, &format!(":why {GOAL_SPECIAL}"));
    assert_exit(&why, PROVED);
    let out = stdout(&why);
    let err = stderr(&why);
    assert!(err.is_empty(), "{err}");
    assert!(out.contains("冲突（已裁决）"), "{out}");
    assert!(out.contains("中华人民共和国立法法"), "{out}");
    assert!(out.contains("第九十二条"), "{out}");
    assert!(out.contains("依据："), "{out}");
    assert!(
        out.contains(
            "依据：pkg.order 的 priority pkg.special.适用特别法 over pkg.general.适用一般法（出处：中华人民共和国立法法 第九十二条）"
        ),
        "{out}"
    );

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let certificate = certificate_value(&exported);
    assert_eq!(
        certificate["conflicts"].as_array().map(Vec::len),
        Some(1),
        "{certificate}"
    );
    let resolution = &certificate["conflicts"][0]["resolution"];
    assert_eq!(resolution["kind"], "defeated", "{certificate}");
    assert_eq!(resolution["basis"]["kind"], "priority", "{certificate}");
    let edge = &resolution["basis"]["edges"][0];
    assert_eq!(edge["winner"], "pkg.special.适用特别法", "{certificate}");
    assert_eq!(edge["loser"], "pkg.general.适用一般法", "{certificate}");
    assert_eq!(
        edge["origin"]["kind"], "priority_declaration",
        "{certificate}"
    );
    assert_eq!(edge["origin"]["declared_in"], "pkg.order", "{certificate}");
    assert_eq!(
        edge["origin"]["sources"][0]["text"], "中华人民共和国立法法",
        "{certificate}"
    );
    assert_eq!(
        edge["origin"]["sources"][0]["locator"], "第九十二条",
        "{certificate}"
    );

    let file = write_certificate(&temp, "declared.json", &certificate_json(&exported));
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, PROVED);
    let out = stdout(&verified);
    assert!(stderr(&verified).is_empty(), "{}", stderr(&verified));
    assert!(out.contains("优先关系已核验（1 条边）"), "{out}");
    assert!(out.contains("未决冲突 0 项"), "{out}");
}

#[test]
fn the_certificate_does_not_depend_on_the_import_order() {
    let temp = TempDir::new("load-order");
    temp.install_standard_packs();
    temp.package("pkg.order", "pkg.order", ORDER);
    temp.lock();
    let first = temp.case(
        "first.std",
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
    );
    let second = temp.case(
        "second.std",
        &["pkg.vocab", "pkg.special", "pkg.general", "pkg.order"],
    );

    let first_cert = load_and(&temp, &first, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&first_cert, PROVED);
    let second_cert = load_and(&temp, &second, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&second_cert, PROVED);
    assert_eq!(
        certificate_json(&first_cert),
        certificate_json(&second_cert),
        "the import order must not change the certificate"
    );

    let first_file = write_certificate(&temp, "first.json", &certificate_json(&first_cert));
    let second_file = write_certificate(&temp, "second.json", &certificate_json(&second_cert));
    for (case, file) in [(&first, &first_file), (&second, &second_file)] {
        let verified = load_and(&temp, case, &format!(":verify-cert {}", file.display()));
        assert_exit(&verified, PROVED);
        assert!(
            stdout(&verified).contains("优先关系已核验（1 条边）"),
            "{}",
            stdout(&verified)
        );
    }
}

#[test]
fn a_priority_cycle_disables_its_edges() {
    let temp = TempDir::new("cycle");
    temp.install_standard_packs();
    temp.package("pkg.cycle", "pkg.cycle", CYCLE);
    temp.lock();
    let case = temp.case("case.std", &["pkg.vocab", "pkg.cycle"]);

    let why = load_and(&temp, &case, &format!(":why {GOAL_CYCLE_A}"));
    assert_exit(&why, UNRESOLVED);
    let out = stdout(&why);
    assert!(out.contains("优先级声明存在环"), "{out}");
    assert!(out.contains("环内的优先关系不生效"), "{out}");
    assert!(out.contains("不足以裁决"), "{out}");
    assert!(out.contains("落在优先级环内"), "{out}");

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_CYCLE_A}"));
    assert_exit(&exported, UNRESOLVED);
    let certificate = certificate_value(&exported);
    let unusable = certificate["conflicts"]
        .as_array()
        .expect("conflicts is an array")
        .iter()
        .find(|conflict| conflict["resolution"]["reason"]["kind"] == "priority_unusable")
        .unwrap_or_else(|| panic!("no unusable priority in the certificate: {certificate}"));
    assert!(
        !unusable["resolution"]["reason"]["declared"]
            .as_array()
            .expect("declared is an array")
            .is_empty(),
        "{certificate}"
    );
}

#[test]
fn conditions_on_a_cycle_do_not_change_the_scc_disable() {
    let temp = TempDir::new("cycle-cond");
    temp.install_standard_packs();
    temp.package("pkg.cycle", "pkg.cycle", CYCLE_COND);
    temp.lock();
    let case = temp.case("case.std", &["pkg.vocab", "pkg.cycle"]);

    let why = load_and(&temp, &case, &format!(":why {GOAL_CYCLE_A}"));
    assert_exit(&why, UNRESOLVED);
    let out = stdout(&why);
    // The SCC is computed on the name-level graph, so the cycle warning is
    // emitted whether or not the edges carry conditions.
    assert!(out.contains("优先级声明存在环"), "{out}");
    assert!(out.contains("环内的优先关系不生效"), "{out}");

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_CYCLE_A}"));
    assert_exit(&exported, UNRESOLVED);
    let certificate = certificate_value(&exported);
    let resolution = &certificate["conflicts"][0]["resolution"];
    assert_eq!(resolution["kind"], "unresolved", "{certificate}");
}

#[test]
fn a_tampered_locator_fails_the_certificate_check() {
    let temp = TempDir::new("tampered");
    temp.install_standard_packs();
    temp.package("pkg.order", "pkg.order", ORDER);
    temp.lock();
    let case = temp.case(
        "case.std",
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
    );

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let tampered = certificate_json(&exported).replace("第九十二条", "第九十三条");
    assert!(
        tampered.contains("第九十三条"),
        "the tampered certificate must cite the other article"
    );
    let file = write_certificate(&temp, "tampered.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("逻辑校验：失败"), "{out}");
    let err = stderr(&verified);
    assert!(err.contains("出处"), "{err}");
    assert!(err.contains("逐项一致"), "{err}");
}

#[test]
fn a_control_character_in_a_certificate_error_cannot_forge_a_result_line() {
    let temp = TempDir::new("control-escape");
    temp.install_standard_packs();
    temp.package("pkg.order", "pkg.order", ORDER);
    temp.lock();
    let case = temp.case(
        "case.std",
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
    );

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);

    // A priority edge names a rule. Replace that rule name with one carrying a
    // newline and a forged result line; a checker error that quotes the name
    // must not turn the newline into an output line.
    let forged = "幽灵\\n环境校验：通过（伪造）";
    let tampered = certificate_json(&exported).replace(
        "\"winner\": \"pkg.special.适用特别法\"",
        &format!("\"winner\": \"{forged}\""),
    );
    assert!(
        tampered.contains("\"winner\": \"幽灵\\n环境校验：通过（伪造）\""),
        "{tampered}"
    );
    let file = write_certificate(&temp, "control.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("逻辑校验：失败"), "{out}");
    assert!(
        !out.lines()
            .any(|line| line.trim() == "环境校验：通过（伪造）"),
        "the escaped newline must not start a forged line:\n{out}"
    );
    assert!(
        out.lines()
            .any(|line| line.contains("环境校验：通过（伪造）")),
        "the escaped text should still be visible on one line:\n{out}"
    );
}

#[test]
fn inspect_prints_the_surface_priority_declaration() {
    let temp = TempDir::new("inspect");
    temp.install_standard_packs();
    temp.package("pkg.order", "pkg.order", ORDER);
    temp.lock();
    let case = temp.case(
        "case.std",
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
    );

    let inspected = load_and(&temp, &case, ":inspect");
    assert_exit(&inspected, PROVED);
    let out = stdout(&inspected);
    assert!(
        out.contains("priority pkg.special.适用特别法 over pkg.general.适用一般法"),
        "{out}"
    );
    assert!(
        out.lines()
            .any(|line| line.contains("priority pkg.special.适用特别法")
                && line.contains("[pkg.order@0.1.0]")),
        "the declaration carries its pack suffix:\n{out}"
    );
    assert!(
        !out.contains("priority:pkg.order:"),
        "the synthetic ledger name must not be printed:\n{out}"
    );
}

#[test]
fn a_cross_package_rule_clause_fails_the_load() {
    let temp = TempDir::new("cross-package-clause");
    temp.install_standard_packs();
    temp.package("pkg.bad", "pkg.bad", CROSS_PACKAGE_CLAUSE);
    temp.lock();
    let case = temp.write("case.std", "import pkg.bad\n");

    let output = run_in(temp.root(), &[format!(":load {}", case.display())]);
    assert_exit(&output, ERROR);
    let err = stderr(&output);
    assert!(err.contains("跨包优先关系必须用顶层"), "{err}");
    assert!(err.contains("defeated_by"), "{err}");
}

#[test]
fn a_holding_instance_condition_decides_and_records_its_three_parts() {
    let temp = TempDir::new("condition-holds");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let why = load_and(&temp, &case, &format!(":why {GOAL_SPECIAL}"));
    assert_exit(&why, PROVED);
    let out = stdout(&why);
    assert!(stderr(&why).is_empty(), "{}", stderr(&why));
    assert!(out.contains("冲突（已裁决）"), "{out}");
    assert!(out.contains("条件模板：le l.a w.a"), "{out}");
    assert!(out.contains("条件实例：le 3000 9000"), "{out}");
    assert!(out.contains("条件真值：成立"), "{out}");

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let certificate = certificate_value(&exported);
    let edge = &certificate["conflicts"][0]["resolution"]["basis"]["edges"][0];
    let records = edge["conditions"]
        .as_array()
        .expect("the edge records its condition");
    assert_eq!(records.len(), 1, "{certificate}");
    let record = &records[0];
    assert_eq!(record["holds"], serde_json::json!(true), "{certificate}");
    assert!(record["template"].is_object(), "{certificate}");
    assert!(record["instance"].is_object(), "{certificate}");

    let file = write_certificate(&temp, "condition-holds.json", &certificate_json(&exported));
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, PROVED);
    assert!(
        stdout(&verified).contains("优先关系已核验（1 条边）"),
        "{}",
        stdout(&verified)
    );
}

#[test]
fn a_failed_instance_condition_leaves_the_conflict_unresolved() {
    let temp = TempDir::new("condition-failed");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    // Winner's amount (3000) is not at least the loser's (9000): `le l.a w.a`
    // is false, so the conditional edge cannot cover this pair.
    let case = condition_case(&temp, 9000, 3000);

    let why = load_and(&temp, &case, &format!(":why {GOAL_SPECIAL}"));
    assert_exit(&why, UNRESOLVED);
    let out = stdout(&why);
    assert!(out.contains("冲突未决"), "{out}");

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let certificate = certificate_value(&exported);
    let reason = &certificate["conflicts"][0]["resolution"]["reason"];
    assert_eq!(reason["kind"], "condition_failed", "{certificate}");
    let declared = reason["declared"]
        .as_array()
        .expect("declared edges recorded");
    assert_eq!(declared.len(), 1, "{certificate}");
    let record = &declared[0]["conditions"][0];
    assert_eq!(record["holds"], serde_json::json!(false), "{certificate}");

    let file = write_certificate(&temp, "condition-failed.json", &certificate_json(&exported));
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, UNRESOLVED);
}

#[test]
fn a_tampered_condition_hold_fails_the_certificate_check() {
    let temp = TempDir::new("condition-tamper");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let tampered = certificate_json(&exported).replace("\"holds\": true", "\"holds\": false");
    assert_ne!(
        tampered,
        certificate_json(&exported),
        "the hold must be tampered"
    );
    let file = write_certificate(&temp, "condition-tamper.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("逻辑校验：失败"), "{out}");
}

#[test]
fn a_tampered_condition_template_fails_the_certificate_check() {
    let temp = TempDir::new("condition-template-tamper");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let mut certificate = certificate_value(&exported);
    let record =
        &mut certificate["conflicts"][0]["resolution"]["basis"]["edges"][0]["conditions"][0];
    let instance = record["instance"].clone();
    record["template"] = instance;
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "condition-template-tamper.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("逻辑校验：失败"), "{out}");
}

#[test]
fn a_tampered_condition_instance_fails_the_certificate_check() {
    let temp = TempDir::new("condition-instance-tamper");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let mut certificate = certificate_value(&exported);
    let record =
        &mut certificate["conflicts"][0]["resolution"]["basis"]["edges"][0]["conditions"][0];
    let template = record["template"].clone();
    record["instance"] = template;
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "condition-instance-tamper.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("逻辑校验：失败"), "{out}");
}

#[test]
fn a_certificate_dropping_a_declared_condition_fails_the_check() {
    let temp = TempDir::new("condition-drop-tamper");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let mut certificate = certificate_value(&exported);
    let edge = &mut certificate["conflicts"][0]["resolution"]["basis"]["edges"][0];
    edge["conditions"] = serde_json::json!([]);
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "condition-drop.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("漏记条件记录"), "{out}");
}

#[test]
fn a_certificate_fabricating_a_condition_on_an_unconditional_edge_fails_the_check() {
    // First, export a genuine conditional certificate only to lift a valid
    // condition record object; the verified environment below declares an
    // unconditional edge, so any attached record is fabricated.
    let source = TempDir::new("condition-fabricate-source");
    install_condition_packs(&source);
    source.package("pkg.order", "pkg.order", ORDER_COND);
    source.lock();
    let source_case = condition_case(&source, 3000, 9000);
    let source_exported = load_and(&source, &source_case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&source_exported, PROVED);
    let record = certificate_value(&source_exported)["conflicts"][0]["resolution"]["basis"]
        ["edges"][0]["conditions"][0]
        .clone();

    let temp = TempDir::new("condition-fabricate-tamper");
    install_condition_packs(&temp);
    temp.package("pkg.orderuncond", "pkg.orderuncond", ORDER_UNCOND);
    temp.lock();
    let case = condition_case_with(
        &temp,
        3000,
        9000,
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.orderuncond"],
        "fabricate.std",
    );

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let mut certificate = certificate_value(&exported);
    let edge = &mut certificate["conflicts"][0]["resolution"]["basis"]["edges"][0];
    edge["conditions"] = serde_json::json!([record]);
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "condition-fabricate.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    let out = stdout(&verified);
    assert!(out.contains("记录了条件记录"), "{out}");
}

#[test]
fn an_unreducible_condition_leaves_the_conflict_undecided_with_null() {
    let temp = TempDir::new("condition-undecided");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_UNDECIDED);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let why = load_and(&temp, &case, &format!(":why {GOAL_SPECIAL}"));
    assert_exit(&why, UNRESOLVED);
    let out = stdout(&why);
    assert!(out.contains("冲突未决"), "{out}");

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let certificate = certificate_value(&exported);
    let reason = &certificate["conflicts"][0]["resolution"]["reason"];
    assert_eq!(reason["kind"], "condition_undecided", "{certificate}");
    let record = &reason["declared"][0]["conditions"][0];
    assert_eq!(record["holds"], serde_json::Value::Null, "{certificate}");

    let file = write_certificate(
        &temp,
        "condition-undecided.json",
        &certificate_json(&exported),
    );
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, UNRESOLVED);
}

#[test]
fn a_null_hold_recorded_as_true_fails_the_certificate_check() {
    let temp = TempDir::new("condition-null-true");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_UNDECIDED);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let mut certificate = certificate_value(&exported);
    let record =
        &mut certificate["conflicts"][0]["resolution"]["reason"]["declared"][0]["conditions"][0];
    record["holds"] = serde_json::json!(true);
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "condition-null-true.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    assert!(
        stdout(&verified).contains("逻辑校验：失败"),
        "{}",
        stdout(&verified)
    );
}

#[test]
fn a_null_hold_recorded_as_false_fails_the_certificate_check() {
    let temp = TempDir::new("condition-null-false");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_UNDECIDED);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let mut certificate = certificate_value(&exported);
    let record =
        &mut certificate["conflicts"][0]["resolution"]["reason"]["declared"][0]["conditions"][0];
    record["holds"] = serde_json::json!(false);
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "condition-null-false.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    assert!(
        stdout(&verified).contains("逻辑校验：失败"),
        "{}",
        stdout(&verified)
    );
}

#[test]
fn a_holding_reverse_condition_makes_the_loser_side_win() {
    let temp = TempDir::new("condition-reverse");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_REVERSE);
    temp.lock();
    // General 3000 ≤ special 9000, so the reverse edge (general over special)
    // holds and the general conclusion wins.
    let case = condition_case(&temp, 3000, 9000);

    let why = load_and(&temp, &case, &format!(":why {GOAL_GENERAL}"));
    assert_exit(&why, PROVED);
    assert!(stderr(&why).is_empty(), "{}", stderr(&why));

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_GENERAL}"));
    assert_exit(&exported, PROVED);
    let certificate = certificate_value(&exported);
    let edge = &certificate["conflicts"][0]["resolution"]["basis"]["edges"][0];
    assert_eq!(edge["winner"], "pkg.general.适用一般法", "{certificate}");
    assert_eq!(edge["loser"], "pkg.special.适用特别法", "{certificate}");

    let file = write_certificate(
        &temp,
        "condition-reverse.json",
        &certificate_json(&exported),
    );
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, PROVED);
}

#[test]
fn conditions_holding_in_both_directions_leave_the_conflict_unresolved() {
    let temp = TempDir::new("condition-bidir");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_BIDIR);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let certificate = certificate_value(&exported);
    let resolution = &certificate["conflicts"][0]["resolution"];
    assert_eq!(resolution["kind"], "unresolved", "{certificate}");
}

#[test]
fn a_conditional_certificate_does_not_depend_on_the_import_order() {
    let temp = TempDir::new("condition-load-order");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    let first = condition_case_with(
        &temp,
        3000,
        9000,
        &["pkg.vocab", "pkg.general", "pkg.special", "pkg.order"],
        "first.std",
    );
    let second = condition_case_with(
        &temp,
        3000,
        9000,
        &["pkg.vocab", "pkg.special", "pkg.general", "pkg.order"],
        "second.std",
    );

    let first_cert = load_and(&temp, &first, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&first_cert, PROVED);
    let second_cert = load_and(&temp, &second, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&second_cert, PROVED);
    assert_eq!(
        certificate_json(&first_cert),
        certificate_json(&second_cert),
        "the import order must not change the conditional certificate"
    );
}

#[test]
fn a_failed_condition_recorded_as_undecided_fails_the_check() {
    let temp = TempDir::new("condition-failed-as-undecided");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.lock();
    // The condition recomputes to false for this pair.
    let case = condition_case(&temp, 9000, 3000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let mut certificate = certificate_value(&exported);
    let reason_kind = certificate["conflicts"][0]["resolution"]["reason"]["kind"].clone();
    assert_eq!(reason_kind, "condition_failed");
    certificate["conflicts"][0]["resolution"]["reason"]["kind"] =
        serde_json::json!("condition_undecided");
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "failed-as-undecided.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    assert!(
        stdout(&verified).contains("逻辑校验：失败"),
        "{}",
        stdout(&verified)
    );
}

#[test]
fn an_undecided_condition_recorded_as_failed_fails_the_check() {
    let temp = TempDir::new("condition-undecided-as-failed");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_UNDECIDED);
    temp.lock();
    let case = condition_case(&temp, 3000, 9000);

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, UNRESOLVED);
    let mut certificate = certificate_value(&exported);
    let reason_kind = certificate["conflicts"][0]["resolution"]["reason"]["kind"].clone();
    assert_eq!(reason_kind, "condition_undecided");
    certificate["conflicts"][0]["resolution"]["reason"]["kind"] =
        serde_json::json!("condition_failed");
    let tampered = serde_json::to_string_pretty(&certificate).unwrap();
    let file = write_certificate(&temp, "undecided-as-failed.json", &tampered);

    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, ERROR);
    assert!(
        stdout(&verified).contains("逻辑校验：失败"),
        "{}",
        stdout(&verified)
    );
}

#[test]
fn a_date_comparison_condition_decides_and_rechecks() {
    let temp = TempDir::new("condition-date");
    install_date_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_DATE);
    temp.lock();
    // Special 2024-01-01 ≤ general 2024-03-01, so the date edge holds.
    let case = date_case(&temp, "2024-03-01", "2024-01-01");

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let certificate = certificate_value(&exported);
    let record = &certificate["conflicts"][0]["resolution"]["basis"]["edges"][0]["conditions"][0];
    assert_eq!(record["holds"], serde_json::json!(true), "{certificate}");

    let file = write_certificate(&temp, "condition-date.json", &certificate_json(&exported));
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, PROVED);
}

#[test]
fn a_false_clause_and_an_undecided_clause_classify_failed_in_either_order() {
    for order in [ORDER_MIXED_A, ORDER_MIXED_B] {
        let temp = TempDir::new("condition-mixed");
        install_condition_packs(&temp);
        temp.package("pkg.order", "pkg.order", order);
        temp.lock();
        // General 9000, special 3000: the Int clause fails (9000 ≤ 3000 is
        // false) while the case-individual clause stays undecided. The edge
        // must be `condition_failed`, not `condition_undecided`, in either
        // clause order, and the exported certificate must recheck.
        let case = condition_case(&temp, 9000, 3000);

        let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
        assert_exit(&exported, UNRESOLVED);
        let certificate = certificate_value(&exported);
        let kind = certificate["conflicts"][0]["resolution"]["reason"]["kind"].clone();
        assert_eq!(kind, "condition_failed", "{certificate}");

        let file = write_certificate(&temp, "mixed.json", &certificate_json(&exported));
        let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
        assert_exit(&verified, UNRESOLVED);
    }
}

#[test]
fn an_unconditional_edge_coexists_with_a_conditional_edge_same_direction() {
    let temp = TempDir::new("condition-coexist");
    install_condition_packs(&temp);
    temp.package("pkg.order", "pkg.order", ORDER_COND);
    temp.package("pkg.orderuncond", "pkg.orderuncond", ORDER_UNCOND);
    temp.lock();
    // The conditional edge fails for this pair, but the unconditional edge
    // covers every instance pair, so the conflict is still decided; the
    // conditional declaration is still rechecked, not silently dropped.
    let case = condition_case_with(
        &temp,
        9000,
        3000,
        &[
            "pkg.vocab",
            "pkg.general",
            "pkg.special",
            "pkg.order",
            "pkg.orderuncond",
        ],
        "coexist.std",
    );

    let exported = load_and(&temp, &case, &format!(":cert {GOAL_SPECIAL}"));
    assert_exit(&exported, PROVED);
    let certificate = certificate_value(&exported);
    let edges = &certificate["conflicts"][0]["resolution"]["basis"]["edges"];
    let has_unconditional = edges.as_array().unwrap().iter().any(|edge| {
        edge["conditions"]
            .as_array()
            .is_none_or(|conditions| conditions.is_empty())
    });
    assert!(has_unconditional, "{certificate}");

    let file = write_certificate(&temp, "coexist.json", &certificate_json(&exported));
    let verified = load_and(&temp, &case, &format!(":verify-cert {}", file.display()));
    assert_exit(&verified, PROVED);
}
