// rcat: a small `cat` in Rust (std, static musl). Copies each file named in argv to stdout, in
// order, or stdin when there is no argument; `-` names stdin. A file that cannot be opened or read
// is reported on stderr ("rcat: NAME: ERROR") and the run continues; the exit status is 1 if any
// file failed, else 0. At the end the total number of bytes copied is written to stderr.
use std::fs::File;
use std::io::{self, Read, Write};

fn copy(src: &mut dyn Read, out: &mut dyn Write) -> io::Result<u64> {
    let mut buf = [0u8; 4096];
    let mut total = 0u64;
    loop {
        let n = match src.read(&mut buf) {
            Ok(0) => return Ok(total),
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        };
        out.write_all(&buf[..n])?;
        total += n as u64;
    }
}

fn main() {
    let mut names: Vec<_> = std::env::args_os().skip(1).collect();
    if names.is_empty() {
        names.push("-".into());
    }
    let stdout = io::stdout();
    let mut out = stdout.lock();
    let mut failed = false;
    let mut total = 0u64;
    for name in &names {
        let r = if name == "-" {
            copy(&mut io::stdin().lock(), &mut out)
        } else {
            File::open(name).and_then(|mut f| copy(&mut f, &mut out))
        };
        match r {
            Ok(n) => total += n,
            Err(e) => {
                let _ = out.flush();
                eprintln!("rcat: {}: {}", name.to_string_lossy(), e);
                failed = true;
            }
        }
    }
    let _ = out.flush();
    eprintln!("rcat: {} bytes", total);
    std::process::exit(if failed { 1 } else { 0 });
}
