#!/usr/bin/env bash
set -euo pipefail

script=$(cd "$(dirname "$0")/../scripts" && pwd)/cloudflare_deploy_state.sh
fixture=$(mktemp -d)
trap 'rm -rf "$fixture"' EXIT
cd "$fixture"

git init -q
mkdir -p .github/workflows bin
touch .github/workflows/deploy-cloudflare.yml
git add .github
git -c user.name=fixture -c user.email=fixture@example.test commit -qm fixture
export GITHUB_WORKFLOW_SHA GITHUB_REPOSITORY=fixture/repo GITHUB_EVENT_NAME=schedule GITHUB_RUN_ATTEMPT=1
export GITHUB_RUN_ID=123 GITHUB_SERVER_URL=https://github.com GITHUB_OUTPUT="$fixture/output"
export CLOUDFLARE_ACCOUNT_ID=account D1_CATALOG_ID=database SEED_D1_FULL=''
export NEXT_PUBLIC_SITE_URL=https://example.test NEXT_PUBLIC_PHYSICS=1
export NEXT_PUBLIC_SUPPORT_URL='' NEXT_PUBLIC_SPONSOR_URL='' NEXT_PUBLIC_CARD_URL='' NEXT_PUBLIC_GITHUB_SPONSORS_URL=''
export PATH="$fixture/bin:$PATH"
GITHUB_WORKFLOW_SHA=$(git rev-parse HEAD)

cat > bin/gh <<'SH'
#!/usr/bin/env bash
set -euo pipefail
case "$2" in
  'repos/fixture/repo/deployments?environment=cloudflare-production&per_page=1') cat latest.json ;;
  'repos/fixture/repo/deployments/123/statuses?per_page=1') cat status.txt ;;
  'repos/fixture/repo/contents/.github/workflows/deploy-cloudflare.yml?ref='*) echo 0123456789abcdef0123456789abcdef01234567 ;;
  --method)
    case "$4" in
      repos/fixture/repo/deployments)
        jq '[. + {id: 123}]' > latest.json
        echo pending > status.txt
        # Model a 502 after GitHub stored the deployment but before the runner received the ID.
        if [[ ${FAIL_CREATE_RESPONSE:-} == 1 ]]; then exit 1; fi
        echo 123
        ;;
      repos/fixture/repo/deployments/123/statuses) echo "${6#state=}" > status.txt ;;
      *) exit 2 ;;
    esac
    ;;
  *) exit 2 ;;
esac
SH
chmod +x bin/gh

check() {
  : > "$GITHUB_OUTPUT"
  bash "$script" check
  grep -qx "deploy=$1" "$GITHUB_OUTPUT"
}

echo '[]' > latest.json
check true
export DEPLOY_FINGERPRINT
DEPLOY_FINGERPRINT=$(sed -n 's/^fingerprint=//p' "$GITHUB_OUTPUT")
[[ $DEPLOY_FINGERPRINT =~ ^[0-9a-f]{64}$ ]]

bash "$script" begin
DEPLOYMENT_ID=123 SMOKE_OUTCOME=success bash "$script" finish
check false
jq '.[0].payload |= tojson' latest.json > string-payload.json
mv string-payload.json latest.json
check false

: > "$GITHUB_OUTPUT"
if FAIL_CREATE_RESPONSE=1 bash "$script" begin; then exit 1; fi
[[ ! -s $GITHUB_OUTPUT ]]
check true
bash "$script" begin
DEPLOYMENT_ID=123 SMOKE_OUTCOME=success bash "$script" finish
check false

# A queued run reads a newer main than its own commit, and after the short read the checkout is a shallow partial clone
# that does not hold that commit: Git must not fetch it by itself (its whole history: the deploy of 31 Dec 2026 stayed
# there for an hour). The workflow's file is asked from GitHub's API, and the changed workflow deploys.
git config protocol.ext.allow always
git config remote.origin.url "ext::touch $fixture/fetched"
git config remote.origin.promisor true
git config remote.origin.partialclonefilter blob:none
GITHUB_WORKFLOW_SHA=89abcdef0123456789abcdef0123456789abcdef
check true
[[ ! -e $fixture/fetched ]]
