From HB Require Import structures.
From mathcomp Require Import all_ssreflect.
From extructures Require Import ord fset fmap ffun fperm.
From nominal Require Import axioms name structures.
From nominal.support Require Import basic.
From nominal.instances Require Import function.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Theory.

Variables T S R W : renamingType.

Local Open Scope fset_scope.

Lemma app_finsupp (f : T -> S) x N :
  finsupp f N -> finsupp x N -> finsupp (f x) N.
Proof.
by move=> fs_f fs_x s sN; rewrite -rename_funE (fs_f _ sN) (fs_x _ sN).
Qed.

Lemma app_finsupp_eqv (f : T -> S) x Nx :
  Equivariant f -> finsupp x Nx -> finsupp (f x) Nx.
Proof.
move=> eqv_f; apply: app_finsupp; exact: eqvar_finsupp.
Qed.

Lemma app_has_finsupp_eqv (f : T -> S) x :
  Equivariant f ->
  (exists N, finsupp x N) ->
  exists N, finsupp (f x) N.
Proof.
move=> eqv_f [Nx x_Nx]; exists Nx; exact: app_finsupp_eqv.
Qed.

Lemma app_finsupp_eqv_inj (f : T -> S) x N :
  Equivariant f -> injective f ->
  finsupp (f x) N ->
  finsupp x N.
Proof.
move=> eqv_f inj_f fx_N s s_N; apply: inj_f.
have {1} <- : rename s f = f by apply: equivariantP; rewrite fdisjoints0.
by rewrite rename_funE (fx_N _ s_N).
Qed.

Lemma finsupp_eqv_inj (f : T -> S) x N :
  Equivariant f -> injective f ->
  finsupp (f x) N = finsupp x N.
Proof.
move=> eqv_f inj_f; apply: PropE; split; last exact: app_finsupp_eqv.
exact: app_finsupp_eqv_inj.
Qed.

Lemma app_minsupp_eqv (f : T -> S) x N :
  Equivariant f -> injective f ->
  minsupp (f x) N = minsupp x N.
Proof.
move=> eqv_f inj_f; apply: PropE; split; move=> [fsN minN].
- split; first exact: app_finsupp_eqv_inj.
  move=> N' fsN'; apply: minN; exact: app_finsupp_eqv.
- split; first by exact: app_finsupp_eqv.
  by move=> N' x_N'; apply: minN; apply: app_finsupp_eqv_inj.
Qed.

Lemma app_finsupp2 (f : T -> S -> R) x y N :
  finsupp f N -> finsupp x N -> finsupp y N ->
  finsupp (f x y) N.
Proof.
move=> fs_f fs_x fs_y s sN.
by rewrite -!rename_funE (fs_f _ sN) (fs_x _ sN) (fs_y _ sN).
Qed.

Lemma app_finsupp2_eqv (f : T -> S -> R) x y N :
  Equivariant f -> finsupp x N -> finsupp y N ->
  finsupp (f x y) N.
Proof.
move=> eqv_f; apply: app_finsupp2; exact: eqvar_finsupp.
Qed.

Lemma app_has_finsupp2_eqv (f : T -> S -> R) x y :
  Equivariant f ->
  (exists N, finsupp x N) -> (exists N, finsupp y N) ->
  exists N, finsupp (f x y) N.
Proof.
move=> fs_f [Nx xNx] [Ny yNy]; exists (Nx :|: Ny).
apply: app_finsupp2_eqv; [apply: finsuppS xNx|apply: finsuppS yNy];
by rewrite ?fsubsetUl // fsubsetUr.
Qed.

Lemma app_finsupp2_eqv_inj (f : T -> S -> R) x y N :
  Equivariant f -> injective2 f ->
  finsupp (f x y) N ->
  finsupp x N /\ finsupp y N.
Proof.
move=> eqv_f inj_f fxy_N.
have xy_N (s : {fperm name}) :
    supp s :#: N -> (rename s x = x) * (rename s y = y).
  by move=> /fxy_N; rewrite -!rename_funE rename0; case/inj_f.
by split=> ??; rewrite xy_N.
Qed.

Lemma app_minsupp2_eqv (f : T -> S -> R) x Nx y Ny :
  Equivariant f -> injective2 f ->
  minsupp x Nx -> minsupp y Ny ->
  minsupp (f x y) (Nx :|: Ny).
Proof.
move=> eqv_f inj_f [xNx min_Nx] [yNy min_Ny].
have {}xNx : finsupp x (Nx :|: Ny) by apply: finsuppS xNx; rewrite fsubsetUl.
have {}yNy : finsupp y (Nx :|: Ny) by apply: finsuppS yNy; rewrite fsubsetUr.
split; first exact: app_finsupp2_eqv.
move=> N /app_finsupp2_eqv_inj-/(_ inj_f) [x_N y_N].
by rewrite fsubUset min_Nx // min_Ny.
Qed.

End Theory.

Global Instance app_eqvar {T S : renamingType} (f : T -> S) (x : T) :
  Equivariant f ->
  Equivariant x ->
  Equivariant (f x).
Proof. apply: app_finsupp_eqv. Qed.

Class SubRenaming (T S : renamingType) := {
  sub_renaming : T -> S;
  sub_renaming_inj : injective sub_renaming;
  sub_renaming_eqvar : Equivariant sub_renaming;
}.

(*
Lemma sub_renaming_eq_rename {T S} `{SubRenaming T S} s (x x' : T) :
  rename s x = x' ->
  rename s (sub_renaming x) = sub_renaming x'.
Proof.
move=> <-.
have ? :=
*)
