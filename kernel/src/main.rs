mod arena;
mod check;
mod env;
mod error;
mod inductive;
mod parse;
mod quotient;
mod term;
mod universe;
fn main() {
    let threads = match std::env::var("KERNEL_THREADS") {
        Ok(v) => match v.parse::<usize>() {
            Ok(n) if n > 0 => n,
            _ => {
                eprintln!("KERNEL_THREADS must be a positive integer");
                std::process::exit(1)
            }
        },
        Err(_) => std::thread::available_parallelism().map_or(1, usize::from),
    };
    let worker = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(move || {
            let mut input = parse::Input::new(threads);
            let stdin = std::io::stdin();
            let r = input.read(std::io::BufReader::with_capacity(1024 * 1024, stdin.lock()));
            match r {
                Ok(()) => {
                    eprintln!(
                        "checked {} declaration groups ({} threads configured)",
                        input.count, threads
                    );
                    0
                }
                Err(e) => {
                    eprintln!("{e}");
                    e.exit_code()
                }
            }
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
