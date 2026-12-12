{
  description = "Description for the project";

  inputs = {
    flake-parts.url = "github:hercules-ci/flake-parts";
    nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
    # coq-lsp has no release for Rocq 9.2 yet, and nixpkgs only packages
    # released versions; build it from the upstream 9.2 branch instead.
    coq-lsp = {
      url = "github:ejgallego/coq-lsp/v9.2";
      flake = false;
    };
  };

  outputs = inputs@{ self, flake-parts, nixpkgs, ... }:
    flake-parts.lib.mkFlake { inherit inputs; } {
      imports = [
        # To import a flake module
        # 1. Add foo to inputs
        # 2. Add foo as a parameter to the outputs function
        # 3. Add here: foo.flakeModule

      ];
      systems = [ "x86_64-linux" "aarch64-linux" "aarch64-darwin" "x86_64-darwin" ];
      perSystem = { config, self', inputs', pkgs, system, ... }: {
        _module.args.pkgs = import nixpkgs {
          inherit system;
          overlays = [ self.overlays.default ];
        };

        # Per-system attributes can be defined here. The self' and inputs'
        # module parameters provide easy access to attributes of the same
        # system.

        packages.default = pkgs.rocqPackages.rocq-nom;

        # Development shell with the library's dependencies and coq-lsp.
        devShells.default = pkgs.mkShell {
          inputsFrom = [ pkgs.rocqPackages.rocq-nom ];
          packages = [ pkgs.rocqPackages.coq-lsp ];
        };

        # Build the library and compile the regression tests in tests/.
        checks.default = pkgs.rocqPackages.rocq-nom.overrideAttrs (old: {
          doCheck = true;
        });
      };
      flake = {
        # The usual flake attributes can be defined here, including system-
        # agnostic ones like nixosModule and system-enumerating ones, although
        # those are more easily expressed in perSystem.

        # Build matrix for .github/workflows/nix-github-actions.yml: one job per
        # check and system.  See github.com/actions/runner-images when these
        # labels retire.
        githubActions = let
          runners = {
            x86_64-linux = "ubuntu-26.04";
            aarch64-linux = "ubuntu-26.04-arm";
            aarch64-darwin = "macos-26";
          };
        in {
          matrix.include = nixpkgs.lib.concatLists (nixpkgs.lib.mapAttrsToList
            (system: os: map (name: {
              inherit name system os;
              attr = "checks.${system}.\"${name}\"";
            }) (builtins.attrNames self.checks.${system}))
            runners);
        };

        overlays.default = pkgsFinal: pkgsPrev: {
          rocqPackages = pkgsPrev.rocqPackages_9_2.overrideScope (final: prev: {
            # A path as the version builds from that source tree.
            coq-lsp = final.callPackage
              "${pkgsPrev.path}/pkgs/development/rocq-modules/coq-lsp"
              { version = "${inputs.coq-lsp}"; };
            rocq-nom = prev.mkRocqDerivation {
              pname = "rocq-nom";
              # A path as the version builds from this source tree; no release
              # (and hence no hash) is needed.
              version = ./.;
              propagatedBuildInputs = [
                final.rocq-core
                final.stdlib
                final.mathcomp.ssreflect
                final.deriving
                final.extructures
              ];
            };
          });
        };
      };
    };
}
