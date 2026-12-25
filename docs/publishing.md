# Publishing proptest

proptest is published to [Mojo Forge](https://prefix.dev/channels/mojo-forge)
(`https://forge.mojolang.org`) as a `noarch` conda package built with
`pixi-build-mojo`. The package configuration lives in the `[package]`
tables of `pixi.toml` and installs the `.mojo` sources under
`lib/mojo/proptest/`, which Mojo finds without any `-I` flag. Because it
ships source rather than a precompiled `.mojoc`, one `noarch` build works
across platforms and across Mojo `>=1.3.0` (including the 1.4 nightlies).

## Building locally

```sh
pixi publish --path . --target-dir /tmp/proptest-build
```

This builds `proptest-<version>-*.conda` into `/tmp/proptest-build`.

## Publishing to Mojo Forge

Releases are published automatically by `.github/workflows/publish.yml`
whenever a `v*` tag is pushed. The workflow authenticates with prefix.dev
via GitHub Actions OIDC (`id-token: write`, no API key secret), sets the
package version from the tag (`pixi workspace version set`), and runs:

```sh
pixi publish --target-channel https://prefix.dev/mojo-forge --generate-attestation
```

The package name `proptest` is claimed on
`https://prefix.dev/channels/mojo-forge/claim` and linked to
`bpr/proptest` (`publish.yml`).

### Releasing a new version

1. Run the tests (`pixi run test`, `pixi run -e mojo14 test`, and
   `pixi run examples`).
2. Bump `version` in `pixi.toml`, commit, and push to `master`.
3. Tag and push:
   ```sh
   git tag v0.2.0
   git push origin v0.2.0
   ```
4. Once the GitHub Actions workflow completes, smoke-test the published
   package in a clean directory against `https://forge.mojolang.org` by
   running `conda.recipe/test_package.mojo`:
   ```sh
   pixi run mojo run /path/to/proptest/conda.recipe/test_package.mojo
   ```

## Legacy rattler-build recipe

`conda.recipe/` holds the older `rattler-build` recipe (precompiled
`.mojoc` for `modular-community`) and the package smoke test
`conda.recipe/test_package.mojo`.
