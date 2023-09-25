{
  description = ''
    Nominal sets in Coq
  '';

  inputs.flake-utils.url = "github:numtide/flake-utils";

  inputs.deriving.url = "github:arthuraa/deriving/v0.2.0";
  inputs.deriving.inputs.nixpkgs.follows = "nixpkgs";
  inputs.deriving.inputs.flake-utils.follows = "flake-utils";

  inputs.extructures.url = "github:arthuraa/extructures/v0.4.0";
  inputs.extructures.inputs.nixpkgs.follows = "nixpkgs";
  inputs.extructures.inputs.flake-utils.follows = "flake-utils";
  inputs.extructures.inputs.deriving.follows = "deriving";

  outputs = { self, nixpkgs, flake-utils, deriving, extructures }:
    flake-utils.lib.eachDefaultSystem (system:
      let pkgs = nixpkgs.legacyPackages.${system};
          derivingSrc = deriving;
          extructuresSrc = extructures;
          lib = pkgs.lib; in rec {
            packages = rec {
              coq = pkgs.coq_8_17;
              coqPackages = pkgs.coqPackages_8_17.overrideScope' (self: super:
                { mathcomp = super.mathcomp.override {
                    version = "2.0.0";
                  };
                  deriving = super.deriving.overrideAttrs (s: {
                    version = "0.2.0";
                    src = derivingSrc;
                  });
                  extructures = super.extructures.overrideAttrs (s: {
                    version = "0.4.0";
                    src = extructuresSrc;
                  });
                });
              ocaml = pkgs.ocaml;
            };

            devShell = pkgs.mkShell {
              packages = with packages; [
                coq
                coqPackages.mathcomp.ssreflect
                coqPackages.deriving
                coqPackages.extructures
                ocaml
              ];
            };
      }
    );
}
