From Coq Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

HB.mixin Record hasRenaming T := {rename : {fperm name} -> T -> T}.

#[short(type="preRenamingType")]
HB.structure Definition PreRenaming := {T & hasRenaming T}.

Notation ren_left_id T :=
  (forall (x : T), rename 1%fperm x = x).

Notation ren_associative T :=
  (forall (s1 s2 : {fperm name}) (x : T),
    rename s1 (rename s2 x) = rename (s1 * s2)%fperm x).

Section PreRenamingTheory.

Variable T : preRenamingType.

Implicit Types (s : {fperm name}) (x y z : T) (N : {fset name}).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition finsupp x N :=
  forall s, supp s :#: N -> rename s x = x.

Definition finsupp_lb x N :=
  forall N', finsupp x N' -> N :<=: N'.

Definition minsupp x N := finsupp x N /\ finsupp_lb x N.


Definition finsupp2 x N :=
  forall n n',
    n \notin N -> n' \notin N -> rename (fperm2 n n') x = x.

Definition finsupp_lb2 x N :=
  forall n n', n \in N -> rename (fperm2 n n') x = x -> n' \in N.

Lemma finsupp_lb2_minsupp x N :
  finsupp x N ->
  finsupp_lb2 x N ->
  minsupp x N.
Proof.
move=> x_N Nmin; split => // N' x_N'; apply/fsubsetP=> n n_N.
move: (fresh _) (freshP (N :|: N')) => n'.
rewrite in_fsetU negb_or; case/andP => n'_N n'_N'.
have [//|n_N'] := boolP (n \in N').
rewrite (Nmin _ _ n_N) // x_N' // in n'_N *.
apply: (fdisjoint_trans (fsubset_supp_fperm2 n n')).
by rewrite !fdisjointUl fdisjoint0s !fdisjoint1s n_N' n'_N'.
Qed.

Lemma minsupp0 x : finsupp x fset0 -> minsupp x fset0.
Proof. by move=> ?; split => // N _; rewrite fsub0set. Qed.

End PreRenamingTheory.

HB.mixin Record isRenaming T of hasRenaming T := {
  rename1 : ren_left_id T;
  renameA : ren_associative T;
}.

#[short(type="renamingType")]
HB.structure Definition Renaming := {T of PreRenaming T & isRenaming T}.

#[short(type="renamingOrdType")]
HB.structure Definition RenamingOrd :=
  {T of Renaming T & Ord.Ord T}.

HB.mixin Record Renaming_isNominal T of Renaming T := {
  nominalP : forall x : T, exists N, finsupp x N;
}.

#[short(type="nominalType")]
HB.structure Definition Nominal :=
  {T of Renaming_isNominal T & Renaming T}.

HB.factory Record isNominal T of hasRenaming T := {
  renameA : ren_associative T;
  nominalP : forall x : T, exists N, finsupp x N;
}.

HB.builders Context T of isNominal T.

Lemma rename1 : ren_left_id T.
Proof.
by move=> x; have [N ->] := nominalP x; rewrite // supp1 fdisjoint0s.
Qed.

HB.instance Definition _ :=
  isRenaming.Build T rename1 renameA.

HB.instance Definition _ :=
  Renaming_isNominal.Build T nominalP.

HB.end.

#[short(type="nominalOrdType")]
HB.structure Definition NominalOrd :=
  {T of Renaming_isNominal T & RenamingOrd T}.

HB.mixin Record Nominal_isDecNominal T of Renaming T := {
  names : T -> {fset name};
  namesP : forall x : T, minsupp x (names x);
}.

#[short(type="decNominalType")]
HB.structure Definition DecNominal :=
  {T of Nominal T & Nominal_isDecNominal T}.

#[short(type="decNominalOrdType")]
HB.structure Definition DecNominalOrd :=
  {T of NominalOrd T & Nominal_isDecNominal T}.

HB.factory Record isDecNominal T of hasRenaming T := {
  names : T -> {fset name};
  renameA : ren_associative T;
  namesP : forall x : T, minsupp x (names x);
}.

HB.builders Context T of isDecNominal T.

Lemma nominalP (x : T) : exists N, finsupp x N.
Proof. by exists (names x); case: (namesP x). Qed.

Implicit Types x : T.

HB.instance Definition _ :=
  isNominal.Build T renameA nominalP.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build T namesP.

HB.end.

HB.mixin Record DecNominal_isTrivial T of Renaming T := {
  renameT : forall s (x : T), rename s x = x;
}.

#[short(type="trivialNominalType")]
HB.structure Definition TrivialNominal :=
  {T of DecNominal_isTrivial T & DecNominal T}.

#[short(type="trivialNominalOrdType")]
HB.structure Definition TrivialNominalOrd :=
  {T of DecNominal_isTrivial T & DecNominalOrd T}.

HB.factory Record isTrivialNominal T := {}.

HB.builders Context T of isTrivialNominal T.

Implicit Types (s : {fperm name}) (x y z : T).

HB.instance Definition _ := hasRenaming.Build T (fun _ x => x).

Let trivial_names x : {fset name} := fset0.

Lemma trivial_names_minsupp x : minsupp x (trivial_names x).
Proof. exact: minsupp0. Qed.

HB.instance Definition _ :=
  isDecNominal.Build T (fun _ _ _ => erefl) trivial_names_minsupp.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build T (fun _ _ => erefl).

HB.end.

Section RenamingTheory.

Variable T : renamingType.
Implicit Types (x y z : T) (s : {fperm name}) (N : {fset name}).
Implicit Types (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma renameK s : cancel (@rename T s) (@rename T s^-1).
Proof. by move=> x; rewrite renameA fperm_mulVs rename1. Qed.

Lemma renameKV s : cancel (@rename T s^-1) (rename s).
Proof. by move=> x; rewrite renameA fperm_mulsV rename1. Qed.

Lemma rename_inj s : injective (@rename T s).
Proof. exact: (can_inj (renameK s)). Qed.

Class Equivariant x :=
  equivariantP : finsupp x fset0.

Lemma eqvarI x :
  (forall s, rename s x = x) ->
  Equivariant x.
Proof. move=> e s _; exact: e. Qed.

Lemma rename0 s x : Equivariant x -> rename s x = x.
Proof. by apply; rewrite fdisjoints0. Qed.

End RenamingTheory.

Prenex Implicits renameA rename1 renameK renameKV rename_inj.
