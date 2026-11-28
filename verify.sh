#!/usr/bin/env bash
set -euo pipefail
repo_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
(cd "$repo_dir/snapshot" && shasum -a 256 -c SHA256SUMS)
exec bash "$repo_dir/snapshot/verify.sh"
