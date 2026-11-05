#!/usr/bin/env bash
set -euo pipefail
checker_dir=$(cd "$(dirname "$0")" && pwd)
exec "$checker_dir/target/release/leap-kernel" < "${IN:?IN must name the input export}"
