From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype.

From deriving Require Import deriving.

From extructures Require Import ord fset fperm.

From nominal Require Import axioms name structures.
From nominal.support Require Import basic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** * Deriving nominal structures for inductive types

    This file derives renaming and decidable nominal structures for inductive
    types whose arguments are themselves renaming (resp. decidable nominal)
    types.  Usage:

    <<
    HB.instance Definition _ := [derive hasIndRenaming for T].
    HB.instance Definition _ := [derive hasIndDecNominal for T].
    >>

    The first form only requires the arguments of [T] to be [renamingType]s;
    the second requires them to be [decNominalType]s.  The derived operations
    are simplified with [deriving_compute]; the [nored] variants skip this
    step. *)

(** Factories that bundle the derived operations with their properties,
    stated without referring to the structures being defined. *)

HB.factory Record hasIndRenaming T := {
  ind_rename : {fperm name} -> T -> T;
  ind_rename1 : forall x, ind_rename 1%fperm x = x;
  ind_renameA : forall s1 s2 x,
    ind_rename s1 (ind_rename s2 x) = ind_rename (s1 * s2)%fperm x;
}.

HB.builders Context T of hasIndRenaming T.

HB.instance Definition _ := hasRenaming.Build T ind_rename.

HB.instance Definition _ := isRenaming.Build T ind_rename1 ind_renameA.

HB.end.

HB.factory Record hasIndDecNominal T := {
  ind_rename : {fperm name} -> T -> T;
  ind_names : T -> {fset name};
  ind_renameA : forall s1 s2 x,
    ind_rename s1 (ind_rename s2 x) = ind_rename (s1 * s2)%fperm x;
  ind_names_supp2 : forall x n n',
    n \notin ind_names x -> n' \notin ind_names x ->
    ind_rename (fperm2 n n') x = x;
  ind_names_lb2 : forall x n n',
    n \in ind_names x -> ind_rename (fperm2 n n') x = x ->
    n' \in ind_names x;
}.

HB.builders Context T of hasIndDecNominal T.

HB.instance Definition _ := hasRenaming.Build T ind_rename.

Lemma ind_rename1 : ren_left_id T.
Proof.
move=> x; move: (fresh _) (freshP (ind_names x)) => n nin.
by rewrite -(fperm2xx n) [LHS]ind_names_supp2.
Qed.

HB.instance Definition _ := isRenaming.Build T ind_rename1 ind_renameA.

Lemma ind_namesP (x : T) : minsupp x (ind_names x).
Proof.
apply: supp_lb2_minsupp; first by apply: supp2_supp; exact: ind_names_supp2.
exact: ind_names_lb2.
Qed.

Lemma ind_nominalP (x : T) : exists N, supp x N.
Proof. by exists (ind_names x); case: (ind_namesP x). Qed.

HB.instance Definition _ := Renaming_isNominal.Build T ind_nominalP.

HB.instance Definition _ := Nominal_isDecNominal.Build T ind_namesP.

HB.end.

Module DerRenamingType.

Import base.

Section RenamingType.

Local Open Scope fset_scope.

Variables T : indDef.
Abbreviation n := (Ind.Def.n T).
Abbreviation D := (Ind.Def.decl T).
Variable sT : forall i, sig_class Renaming.sort (D i).

Import IndF.

Definition ind_rename_aux s :=
  arity_rec
    _ (fun As => hlist' (type_of_arg (T *F T)) As -> hlist' (type_of_arg T) As)
    (fun _ => tt)
    (fun (R : renamingType) As loop args =>
       @rename R s args.(hd) ::: loop args.(tl))
    (fun i As loop args => args.(hd).2 ::: loop args.(tl)).

Definition ind_rename i s : T i -> T i :=
  rec (fun i xs =>
    Roll (Cons (ind_rename_aux s (hnth (sT i) (constr xs)) (args xs)))) i.

Lemma ind_renameE s i xs :
  @ind_rename i s (Roll xs) =
  let xs' := fmap (fun j (x : T j) => (x, @ind_rename j s x)) xs in
  Roll (Cons (ind_rename_aux s (hnth (sT i) (constr xs')) (args xs'))).
Proof. by rewrite /ind_rename recE. Qed.

Lemma ind_rename1 i x : @ind_rename i 1%fperm x = x.
Proof.
elim/indP: i / x => i [j xs].
rewrite !ind_renameE /=; congr (Roll (IndF.Cons _)) => /=.
elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs => //=.
- by move=> R As cAs IH [x xs] /=; rewrite {}IH rename1.
- by move=> j As cAs IH [[x xP] xs] /=; rewrite {}IH xP.
Qed.

Lemma ind_renameA i s1 s2 x :
  @ind_rename i s1 (@ind_rename i s2 x) = @ind_rename i (s1 * s2)%fperm x.
Proof.
elim/indP: i / x => i [j xs].
rewrite !ind_renameE /=; congr (Roll (IndF.Cons _)).
elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs => //=.
- by move=> R As cAs IH [x xs] /=; rewrite {}IH renameA.
- by move=> j As cAs IH [[x xP] xs] /=; rewrite {}IH xP.
Qed.

Definition ind_hasIndRenaming i : hasIndRenaming.axioms_ (T i) :=
  @hasIndRenaming.Axioms_ (T i) _ (@ind_rename1 i) (@ind_renameA i).

End RenamingType.

Definition pack (T : Type) :=
  [infer indType of T with Renaming.sort as sT n sorts D cD in
   cast (fun A => hasIndRenaming.axioms_ A) (Ind.idxE sT)^-1
     (@ind_hasIndRenaming sT cD (Ind.idx sT))].

End DerRenamingType.

Notation "[ 'derive' 'nored' 'hasIndRenaming' 'for' T ]" :=
  (@DerRenamingType.pack T _ id _ _ _ _ _ _ id _ id _ id)
  (at level 0) : form_scope.

Ltac derive_hasIndRenaming T :=
  match eval hnf in [derive nored hasIndRenaming for T] with
  | @hasIndRenaming.Axioms_ _ ?op ?op1 ?opA =>
    let op := eval unfold DerRenamingType.ind_rename,
              DerRenamingType.ind_rename_aux in op in
    let op := eval deriving_compute in op in
    exact (@hasIndRenaming.Axioms_ T op op1 opA)
  end.

Notation "[ 'derive' 'hasIndRenaming' 'for' T ]" :=
  (ltac:(derive_hasIndRenaming T))
  (at level 0) : form_scope.

Module DerDecNominalType.

Import base.

Section DecNominalType.

Local Open Scope fset_scope.

Variables T : indDef.
Abbreviation n := (Ind.Def.n T).
Abbreviation D := (Ind.Def.decl T).
Variable sT : forall i, sig_class DecNominal.sort (D i).

Implicit Types (n : name).

Import IndF.

Definition ind_rename_aux s :=
  arity_rec
    _ (fun As => hlist' (type_of_arg (T *F T)) As -> hlist' (type_of_arg T) As)
    (fun _ => tt)
    (fun (R : decNominalType) As loop args =>
       @rename R s args.(hd) ::: loop args.(tl))
    (fun i As loop args => args.(hd).2 ::: loop args.(tl)).

Definition ind_rename i s : T i -> T i :=
  rec (fun i xs =>
    Roll (Cons (ind_rename_aux s (hnth (sT i) (constr xs)) (args xs)))) i.

Lemma ind_renameE s i xs :
  @ind_rename i s (Roll xs) =
  let xs' := fmap (fun j (x : T j) => (x, @ind_rename j s x)) xs in
  Roll (Cons (ind_rename_aux s (hnth (sT i) (constr xs')) (args xs'))).
Proof. by rewrite /ind_rename recE. Qed.

Definition ind_names_aux :=
  arity_rec
    _ (fun As => hlist' (type_of_arg (T *F (fun _ => {fset name}))) As
                 -> {fset name})
    (fun _ => fset0)
    (fun (R : decNominalType) As loop args =>
       @names R args.(hd) `|` loop args.(tl))
    (fun i As loop args => args.(hd).2 `|` loop args.(tl)).

Definition ind_names : forall i, T i -> {fset name} :=
  rec (fun i xs => ind_names_aux (hnth (sT i) (constr xs)) (args xs)).

Lemma ind_namesE i xs :
  @ind_names i (Roll xs) =
  let xs' := fmap (fun j (x : T j) => (x, @ind_names j x)) xs in
  ind_names_aux (hnth (sT i) (constr xs')) (args xs').
Proof. by rewrite /ind_names recE. Qed.

Lemma ind_renameA i s1 s2 x :
  @ind_rename i s1 (@ind_rename i s2 x) = @ind_rename i (s1 * s2)%fperm x.
Proof.
elim/indP: i / x => i [j xs].
rewrite !ind_renameE /=; congr (Roll (IndF.Cons _)).
elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs => //=.
- by move=> R As cAs IH [x xs] /=; rewrite {}IH renameA.
- by move=> j As cAs IH [[x xP] xs] /=; rewrite {}IH xP.
Qed.

Lemma ind_names_supp2 i x n n' :
  n \notin @ind_names i x -> n' \notin @ind_names i x ->
  @ind_rename i (fperm2 n n') x = x.
Proof.
elim/indP: i / x => i [j xs].
rewrite !ind_renameE !ind_namesE => /= Hn Hn'.
do 2![apply: congr1]=> /=.
elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs Hn Hn'=> //=.
- move=> R As cAs IH [x xs] /=.
  rewrite !in_fsetU /=; case/norP=> n_args n_rargs.
  case/norP=> n'_args n'_rargs.
  by rewrite (supp2_names n_args n'_args) IH.
- move=> j a ac IH [[x xP] xs] /=.
  rewrite !in_fsetU /=; case/norP=> n_args n_rargs.
  case/norP=> n'_args n'_rargs.
  by rewrite xP // IH.
Qed.

Lemma ind_names_lb2 i x n n' :
  n \in @ind_names i x -> @ind_rename i (fperm2 n n') x = x ->
  n' \in @ind_names i x.
Proof.
elim/indP: i / x => i [j xs].
rewrite !ind_renameE !ind_namesE /=.
move=> Hn /Roll_inj/IndF.inj /= Hxs.
elim/arity_ind: {j} _ / (hnth _ j) xs Hn Hxs=> //=.
- move=> R As cAs IH [x xs] /= Hn [Hx Hxs].
  case/fsetUP: Hn=> Hn.
    apply/fsetUP; left; exact: supp_lb2_names Hn Hx.
  by apply/fsetUP; right; apply: IH.
- move=> j As cAs IH [[x xP] xs] /= Hn [Hx Hxs].
  case/fsetUP: Hn=> Hn.
    apply/fsetUP; left; exact: xP Hn Hx.
  by apply/fsetUP; right; apply: IH.
Qed.

Definition ind_hasIndDecNominal i : hasIndDecNominal.axioms_ (T i) :=
  @hasIndDecNominal.Axioms_ (T i) _ _
    (@ind_renameA i) (@ind_names_supp2 i) (@ind_names_lb2 i).

End DecNominalType.

Definition pack (T : Type) :=
  [infer indType of T with DecNominal.sort as sT n sorts D cD in
   cast (fun A => hasIndDecNominal.axioms_ A) (Ind.idxE sT)^-1
     (@ind_hasIndDecNominal sT cD (Ind.idx sT))].

End DerDecNominalType.

Notation "[ 'derive' 'nored' 'hasIndDecNominal' 'for' T ]" :=
  (@DerDecNominalType.pack T _ id _ _ _ _ _ _ id _ id _ id)
  (at level 0) : form_scope.

Ltac derive_hasIndDecNominal T :=
  match eval hnf in [derive nored hasIndDecNominal for T] with
  | @hasIndDecNominal.Axioms_ _ ?op ?nms ?opA ?supp2 ?lb2 =>
    let op := eval unfold DerDecNominalType.ind_rename,
              DerDecNominalType.ind_rename_aux in op in
    let op := eval deriving_compute in op in
    let nms := eval unfold DerDecNominalType.ind_names,
               DerDecNominalType.ind_names_aux in nms in
    let nms := eval deriving_compute in nms in
    exact (@hasIndDecNominal.Axioms_ T op nms opA supp2 lb2)
  end.

Notation "[ 'derive' 'hasIndDecNominal' 'for' T ]" :=
  (ltac:(derive_hasIndDecNominal T))
  (at level 0) : form_scope.
