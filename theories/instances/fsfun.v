From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures.
From nominal.instances Require Import function.
From nominal.support Require Import basic function infer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section FSFun.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : renamingType).
Implicit Types (x y z : T) (f : T -> S).

Record fsfun := FSFun {
  fsfun_val :> T -> S;
  fsfunP : HasFinSupp fsfun_val;
}.
Definition fsfun_of & phant (T -> S) := fsfun.
Identity Coercion fsfun_of_fsfun : fsfun_of >-> fsfun.

Notation "{ 'fsfun' T }" :=
  (fsfun_of (Phant T))
  (at level 0, format "{ 'fsfun'  T }")
  : form_scope.
Implicit Types (fs_f : {fsfun T -> S}).

Lemma fsfun_val_inj : injective fsfun_val.
Proof.
case=> [f fP] [g gP] /= e_fg; rewrite e_fg in fP gP *.
by rewrite (PropI fP gP).
Qed.

Lemma rename_fsfun_subproof s fs_f :
  exists N, supp (rename s (fsfun_val fs_f)) N.
Proof.
case: fs_f => [f [N fs]]; exists (s @` N); exact: supp_rename.
Qed.

Definition rename_fsfun s fs_f :=
  FSFun (rename_fsfun_subproof s fs_f).

HB.instance Definition _ := hasRenaming.Build fsfun rename_fsfun.

Lemma rename_fsfunA : ren_associative fsfun.
Proof.
move=> s1 s2 f; apply: fsfun_val_inj => /=; exact: renameA.
Qed.

Lemma rename_fsfun_nominalP fs_f : exists N, supp fs_f N.
Proof.
case: fs_f => [f [N fs]]; exists N => s dis; apply: fsfun_val_inj => /=.
exact: fs dis.
Qed.

#[hnf]
HB.instance Definition _ :=
  isNominal.Build fsfun rename_fsfunA rename_fsfun_nominalP.

#[hnf]
HB.instance Definition _ :=
  Nominal.copy {fsfun T -> S} fsfun.

#[global]
Instance fsfun_val_eqvar : Equivariant fsfun_val.
Proof. solve_equivariant. Qed.

Lemma rename_fsfunE s fs_f x : rename s fs_f (rename s x) = rename s (fs_f x).
Proof. exact: rename_funE. Qed.

#[global]
Instance fsfun_eqvar (f : T -> S) (fsf : HasFinSupp f) :
  Equivariant f -> Equivariant (FSFun fsf).
Proof.
move=> eqf; apply: (app_supp_eqv_inj (f := fsfun_val)) => //.
exact: fsfun_val_inj.
Qed.

End FSFun.

Notation "{ 'fsfun' T }" :=
  (fsfun_of (Phant T))
  (at level 0, format "{ 'fsfun'  T }")
  : form_scope.

(** * Inference support *)

#[export]
Instance fsfun_val_eqvar_inj (T S : renamingType) :
  EqvarInj (@fsfun_val T S).
Proof. split; [exact: fsfun_val_inj|exact: fsfun_val_eqvar]. Qed.

(** ** Notations for finitely supported and equivariant functions *)

(** These constructors use the expected type to infer the type of the
    function, so that the types of binders in [fun[fs] x => e] can be inferred
    from the context. *)

Definition mkfsfun (T S : renamingType) (f : T -> S) (fsf : HasFinSupp f) :
  {fsfun T -> S} :=
  FSFun fsf.

Arguments mkfsfun {T S} & f {fsf}.

Definition eqfun (T S : renamingType) (f : T -> S) (eqf : Equivariant f) :
  {fsfun T -> S} :=
  FSFun (eqvar_hasfinsupp eqf).

Arguments eqfun {T S} & f {eqf}.

#[export]
Instance eqfun_eqvar (T S : renamingType) (f : T -> S) (eqf : Equivariant f) :
  Equivariant (@eqfun T S f eqf).
Proof. solve_equivariant. Qed.

Notation "'fun[fs]' x .. y => e" :=
  (@mkfsfun _ _ (fun x => .. (@mkfsfun _ _ (fun y => e) _) ..) _)
  (at level 200, x binder, y binder, right associativity).

Notation "'fun[eq]' x => e" :=
  (@eqfun _ _ (fun x => e) _)
  (at level 200, x binder, right associativity).
