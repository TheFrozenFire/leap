use leap_kernel::{parse, verified_driver};
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if !args.is_empty() {
        if args.len() == 2 && args[0] == "snapshot" {
            let export = std::path::PathBuf::from(&args[1]);
            let worker = std::thread::Builder::new()
                .stack_size(parse::STACK_BYTES)
                .spawn(move || leap_kernel::snapshot::create(&export));
            match worker
                .expect("snapshot worker")
                .join()
                .expect("snapshot worker panic")
            {
                Ok(path) => {
                    println!("{}", path.display());
                    return;
                }
                Err(e) => {
                    eprintln!("{e}");
                    std::process::exit(1);
                }
            }
        }
        eprintln!("usage: leap-kernel [snapshot EXPORT]");
        std::process::exit(1);
    }
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => match v.parse::<std::num::NonZeroUsize>() {
            Ok(n) => n,
            Err(_) => {
                eprintln!("KERNEL_THREADS must be a positive integer");
                std::process::exit(1)
            }
        },
        Err(_) => std::thread::available_parallelism().unwrap_or(std::num::NonZeroUsize::MIN),
    };
    let worker = std::thread::Builder::new()
        .name("commit".into())
        .stack_size(parse::STACK_BYTES)
        .spawn(move || {
            let mut input = parse::Input::new(threads);
            // The export's size, when standard input is a file.
            let size = std::fs::metadata("/dev/stdin")
                .ok()
                .filter(|m| m.is_file())
                .map(|m| m.len());
            let r = input.read(std::io::stdin(), size);
            let status = verified_driver::status(r.as_ref().err());
            match r {
                Ok(()) => {
                    eprintln!(
                        "checked {} declaration groups ({} threads configured)",
                        input.count, threads
                    );
                }
                Err(e) => {
                    eprintln!("{e}");
                }
            }
            status
        });
    let result = match worker {
        Ok(worker) => worker.join(),
        Err(error) => {
            eprintln!("cannot create checker thread: {error}");
            std::process::exit(1)
        }
    };
    std::process::exit(result.unwrap_or_else(|_| {
        eprintln!("checker internal panic");
        1
    }));
}
