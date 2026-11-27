//! 集成测试共用的脚手架：命令构造、临时目录/文件、输出解析与常用退出码。
//!
//! 每个测试文件只复用其中一部分 helper，未被引用的项允许触发 dead_code，
//! 因此在模块顶部统一关闭该 lint。

#![allow(dead_code)]

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

/// 常用退出码：证明成功。
pub const PROVED: i32 = 0;

/// 构造指向被测二进制的命令，便于调用方继续追加 `current_dir`、`env`、`arg` 等配置。
pub fn command() -> Command {
    Command::new(env!("CARGO_BIN_EXE_std-deduce"))
}

/// 执行命令并返回完整输出，失败时 panic。
pub fn finish(command: &mut Command) -> Output {
    command
        .output()
        .unwrap_or_else(|error| panic!("failed to run the CLI: {error}"))
}

/// 在当前工作目录运行，参数为命令行片段，返回完整输出。
pub fn run(args: &[String]) -> Output {
    let mut command = command();
    command.args(args);
    finish(&mut command)
}

/// 在指定目录运行，参数为命令行片段，返回完整输出。
pub fn run_in(current_dir: &Path, args: &[String]) -> Output {
    let mut command = command();
    command.current_dir(current_dir).args(args);
    finish(&mut command)
}

fn spawn_repl(current_dir: Option<&Path>, args: &[String], input: &str) -> Output {
    let mut command = command();
    if let Some(dir) = current_dir {
        command.current_dir(dir);
    }
    let mut child = command
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("failed to run the CLI: {error}"));
    child
        .stdin
        .take()
        .expect("stdin is piped")
        .write_all(input.as_bytes())
        .expect("write REPL input");
    child
        .wait_with_output()
        .unwrap_or_else(|error| panic!("failed to wait for the CLI: {error}"))
}

/// 带标准输入在当前工作目录运行。
pub fn run_repl(args: &[String], input: &str) -> Output {
    spawn_repl(None, args, input)
}

/// 带标准输入在指定目录运行（无额外命令参数）。
pub fn run_repl_in(current_dir: &Path, input: &str) -> Output {
    spawn_repl(Some(current_dir), &[], input)
}

/// 带标准输入在指定目录运行，并附加命令参数。
pub fn run_repl_in_with(current_dir: &Path, args: &[String], input: &str) -> Output {
    spawn_repl(Some(current_dir), args, input)
}

/// 解析标准输出为字符串。
pub fn stdout(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).into_owned()
}

/// 解析标准错误为字符串。
pub fn stderr(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).into_owned()
}

/// 仓库根目录（相对 crate 清单目录的上两级）。
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

static NEXT: AtomicU64 = AtomicU64::new(0);

/// 生成临时路径；`extension` 为 `None` 时不带后缀。
pub fn temp_path(prefix: &str, tag: &str, extension: Option<&str>) -> PathBuf {
    let n = NEXT.fetch_add(1, Ordering::Relaxed);
    let mut name = format!("{prefix}-{}-{tag}-{n}", std::process::id());
    if let Some(extension) = extension {
        name.push_str(&format!(".{extension}"));
    }
    std::env::temp_dir().join(name)
}

/// 临时目录，测试结束时整体删除。
pub struct TempDir {
    pub path: PathBuf,
}

impl TempDir {
    pub fn new(tag: &str) -> Self {
        let path = temp_path("std-deduce-test", tag, None);
        fs::create_dir_all(&path)
            .unwrap_or_else(|error| panic!("create {}: {error}", path.display()));
        TempDir { path }
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn root(&self) -> &Path {
        &self.path
    }

    pub fn write(&self, relative: &str, contents: &str) -> PathBuf {
        let path = self.path.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)
                .unwrap_or_else(|error| panic!("create {}: {error}", parent.display()));
        }
        fs::write(&path, contents)
            .unwrap_or_else(|error| panic!("write {}: {error}", path.display()));
        path
    }

    pub fn write_bytes(&self, relative: &str, contents: &[u8]) -> PathBuf {
        let path = self.path.join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)
                .unwrap_or_else(|error| panic!("create {}: {error}", parent.display()));
        }
        fs::write(&path, contents)
            .unwrap_or_else(|error| panic!("write {}: {error}", path.display()));
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// 临时文件，测试结束时删除。
pub struct TempFile {
    pub path: PathBuf,
}

impl TempFile {
    pub fn new(tag: &str, extension: &str, contents: &str) -> Self {
        let path = temp_path("std-deduce-test", tag, Some(extension));
        fs::write(&path, contents)
            .unwrap_or_else(|error| panic!("write {}: {error}", path.display()));
        TempFile { path }
    }

    pub fn json(tag: &str, contents: &str) -> Self {
        Self::new(tag, "json", contents)
    }

    pub fn std(tag: &str, source: &str) -> Self {
        Self::new(tag, "std", source)
    }

    pub fn path_text(&self) -> String {
        self.path.display().to_string()
    }
}

impl Drop for TempFile {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}
