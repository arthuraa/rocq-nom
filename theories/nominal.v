From Coq Require Import String.
From Coq Require Import Logic.FunctionalExtensionality.
From Coq Require Import Logic.PropExtensionality.
From Coq Require Import Logic.Description.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require base.
From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma PropE P Q : (P <-> Q) -> P = Q.
Proof. exact: propositional_extensionality. Qed.

Lemma PropI (P : Prop) (p q : P) : p = q.
Proof. exact: proof_irrelevance. Qed.

Lemma funE (A : Type) (B : A -> Type) (f g : forall x, B x) :
  (forall x, f x = g x) -> f = g.
Proof. exact: functional_extensionality_dep. Qed.

Lemma uchoose (A : Type) (P : A -> Prop) : (exists! x, P x) -> {x : A | P x}.
Proof. exact: constructive_definite_description. Qed.

(* MOVE *)
Section Permutations.

Variable T : ordType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma fperm1V : 1^-1 = 1 :> {fperm T}.
Proof.
by apply: (@fperm_mulIs _ 1); rewrite fperm_mul1s fperm_mulVs.
Qed.

End Permutations.
(* /MOVE *)

CoInductive name : Type := Name of nat.

Definition nat_of_name (n : name) := let: Name n := n in n.

Canonical name_newType := Eval hnf in [newType for nat_of_name].
Definition name_eqMixin := [eqMixin of name by <:].
Canonical name_eqType := Eval hnf in EqType name name_eqMixin.
Definition name_choiceMixin := [choiceMixin of name by <:].
Canonical name_choiceType := Eval hnf in ChoiceType name name_choiceMixin.
Definition name_countMixin := [countMixin of name by <:].
Canonical name_countType := Eval hnf in CountType name name_countMixin.
Definition name_ordMixin := [ordMixin of name by <:].
Canonical name_ordType := Eval hnf in OrdType name name_ordMixin.

Section Fresh.

Local Open Scope fset_scope.

Lemma fresh_key : unit. Proof. exact: tt. Qed.
Definition fresh_def (ns : {fset name}) : name :=
  Name (foldr maxn 0 [seq nat_of_name n | n <- ns]).+1.
Definition fresh := locked_with fresh_key fresh_def.

Lemma freshP ns : fresh ns \notin ns.
Proof.
suff ub: forall n, n \in ns -> nat_of_name n < nat_of_name (fresh ns).
  by apply/negP=> /ub; rewrite ltnn.
move=> [n] /=; rewrite /fresh unlock=> /=; rewrite ltnS inE /=.
elim: {ns} (val ns)=> [|[n'] ns IH] //=.
rewrite inE=> /orP [/eqP[<-]{n'} |/IH h]; first exact: leq_maxl.
by rewrite (leq_trans h) // leq_maxr.
Qed.

Fixpoint freshk k ns :=
  if k is S k' then
    let n := fresh ns in
    n |: freshk k' (n |: ns)
  else fset0.

Lemma freshkP k ns : fdisjoint (freshk k ns) ns.
Proof.
elim: k ns => [|k IH] ns /=; first exact: fdisjoint0s.
apply/fdisjointP=> n /fsetU1P [->|]; first exact: freshP.
move: n; apply/fdisjointP; rewrite fdisjointC.
apply/(fdisjoint_trans (fsubsetUr (fset1 (fresh ns)) ns)).
by rewrite fdisjointC.
Qed.

Lemma size_freshk k ns : size (freshk k ns) = k.
Proof.
elim: k ns=> [//|k IH] ns.
rewrite (lock val) /= -lock sizesU1 IH -add1n; congr addn.
move: (fresh _) (freshP ns)=> n Pn.
move: (freshkP k (n |: ns)); rewrite fdisjointC=> /fdisjointP/(_ n).
by rewrite in_fsetU1 eqxx /= => /(_ erefl) ->.
Qed.

End Fresh.

Module Type AvoidSig.
Local Open Scope fset_scope.
Parameter avoid : {fset name} -> {fset name} -> {fperm name}.
Axiom avoidP : forall D A, fdisjoint (avoid D A @: A) D.
Axiom supp_avoid : forall D A, fdisjoint (supp (avoid D A)) (A :\: D).
End AvoidSig.

Module Export AvoidDef : AvoidSig.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition avoid D A :=
  let ns_old := A :&: D in
  let ns_new := freshk (size ns_old) (A :|: D) in
  let ss := enum_fperm (ns_old :|: ns_new) in
  let s_ok (s : {fperm name}) := s @: ns_old == ns_new in
  odflt 1 (fpick s_ok ss).

Lemma avoidP D A : fdisjoint (avoid D A @: A) D.
Proof.
rewrite /avoid.
move: (size_freshk (size (A :&: D)) (A :|: D)).
move: (freshkP (size (A :&: D)) (A :|: D)).
move: (freshk _ _)=> N dis Psize.
case: fpickP=> [s /eqP Ps|] //=.
  rewrite -enum_fpermE -{2}(fsetID A D) imfsetU Ps=> sub.
  rewrite fdisjointC; apply/fdisjointP=> n n_in_D.
  move: (dis); rewrite in_fsetU negb_or fdisjointC.
  move/fdisjointP/(_ n); rewrite in_fsetU n_in_D orbT=> /(_ erefl) nN //=.
  rewrite nN /= (_ : s @: (A :\: D) = A :\: D) ?in_fsetD ?n_in_D //.
  rewrite -[RHS]imfset_id; apply/eq_in_imfset=> {n_in_D nN} n.
  rewrite in_fsetD=> /andP [nD nA]; apply/suppPn.
  move/fsubsetP/(_ n)/contra: sub; apply.
  rewrite in_fsetU in_fsetI nA (negbTE nD) /=.
  move: dis; rewrite fdisjointC=> /fdisjointP/(_ n).
  by rewrite in_fsetU nA=> /(_ erefl).
move: Psize => /esym Psize P.
have [s sub im_s] := find_fperm Psize.
by rewrite enum_fpermE in sub; move: (P s sub); rewrite im_s eqxx.
Qed.

Lemma supp_avoid D A : fdisjoint (supp (avoid D A)) (A :\: D).
Proof.
rewrite /avoid.
move: (size_freshk (size (A :&: D)) (A :|: D)).
move: (freshkP (size (A :&: D)) (A :|: D)).
move: (freshk _ _)=> N dis Psize.
case: fpickP=> [s /eqP Ps|] //=.
  rewrite -enum_fpermE=> /fsubsetP sub.
  apply/fdisjointP=> n; apply: contraTN; rewrite in_fsetD=> /andP [nD nA].
  move/(_ n)/contra: sub; apply.
  rewrite in_fsetU negb_or in_fsetI (negbTE nD) andbF /=.
  move: dis; rewrite fdisjointC=> /fdisjointP/(_ n); apply.
  by rewrite in_fsetU nA.
move: Psize => /esym Psize P.
have [s sub im_s] := find_fperm Psize.
by rewrite enum_fpermE in sub; move: (P s sub); rewrite im_s eqxx.
Qed.

End AvoidDef.

Module Renaming.

Section Properties.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition left_id T (r : {fperm name} -> T -> T) :=
  forall x, r 1 x = x.

Definition associative T (r : {fperm name} -> T -> T) :=
  forall s1 s2 x, r s1 (r s2 x) = r (s1 * s2) x.

Variable (T : Type) (rename : {fperm name} -> T -> T).

Implicit Types (x y z : T) (s : {fperm name}) (N : {fset name}).

Hypothesis rA : associative rename.

Definition finsupp x N :=
  forall s, fdisjoint (supp s) N -> rename s x = x.

Definition finsupp2 x N :=
  forall n n',
    n \notin N -> n' \notin N -> rename (fperm2 n n') x = x.

Lemma rename1 x N : finsupp x N -> rename 1 x = x.
Proof. by move=> ->; rewrite // supp1 fdisjoint0s. Qed.

Lemma finsupp2_finsupp x N : finsupp2 x N -> finsupp x N.
move=> fs s.
elim/fperm2_rect: s=> [_|n n' s Pn Pn' IH].
  by rewrite -(fperm2xx (fresh N)) fs // freshP.
have [->|neq dis] := altP (n =P n'); first by rewrite fperm2xx fperm_mul1s.
have n_nin: n \notin N.
  move/fdisjointP: dis; apply; rewrite mem_supp fpermM /= (suppPn Pn).
  by rewrite fperm2L eq_sym.
have n'_nin := (fdisjointP dis _ Pn').
have {dis} /IH dis: fdisjoint (supp s) N.
  apply/fdisjointP=> n'' Pn''; move/fdisjointP: dis; apply.
  rewrite mem_supp fpermM /=; case: fperm2P; last by rewrite -mem_supp.
    by rewrite -fperm_supp in Pn''; move=> e; rewrite e (negbTE Pn) in Pn''.
  by move=> _; apply: contra Pn=> /eqP ->.
by rewrite -rA dis fs.
Qed.

Definition minsupp x N :=
  forall N', finsupp x N' -> fsubset N N'.

Definition minsupp2 x N :=
  forall n n', n \in N -> rename (fperm2 n n') x = x -> n' \in N.

Lemma minsupp2_minsupp x N :
  finsupp x N ->
  minsupp2 x N ->
  minsupp x N.
Proof.
move=> x_N Nmin N' x_N'; apply/fsubsetP=> n n_N.
move: (fresh _) (freshP (N :|: N')) => n'.
rewrite in_fsetU negb_or; case/andP => n'_N n'_N'.
have [//|n_N'] := boolP (n \in N').
rewrite (Nmin _ _ n_N) // x_N' // in n'_N *.
apply: (fdisjoint_trans (fsubset_supp_fperm2 n n')).
by rewrite !fdisjointUl fdisjoint0s !fdisjoint1s n_N' n'_N'.
Qed.

End Properties.

Section ClassDef.

Record axioms T (rename : {fperm name} -> T -> T) := Axioms {
  _ : left_id rename;
  _ : associative rename;
}.

Record mixin_of T := Mixin {
  rename : {fperm name} -> T -> T;
  _ : axioms rename
}.

Definition class_of T := mixin_of T.

Structure type := Pack {sort; _ : class_of sort}.
Local Coercion sort : type >-> Sortclass.
Variables (T : Type) (cT : type).
Definition class := let: Pack _ c as cT' := cT return class_of cT' in c.
Definition clone c of phant_id class c := @Pack T c.
Let xT := let: Pack T _ := cT in T.
Notation xclass := (class : class_of xT).

End ClassDef.

Module Import Exports.
Coercion sort : type >-> Sortclass.
Notation renamingType := type.
Notation renamingMixin := mixin_of.
Notation RenamingMixin := Mixin.
Notation RenamingType T m := (@Pack T m).
Notation "[ 'renamingType' 'of' T 'for' cT ]" :=  (@clone T cT _ idfun)
  (at level 0, format "[ 'renamingType'  'of'  T  'for'  cT ]") : form_scope.
Notation "[ 'renamingType' 'of' T ]" := (@clone T _ _ id)
  (at level 0, format "[ 'renamingType'  'of'  T ]") : form_scope.
End Exports.

End Renaming.
Export Renaming.Exports.

Definition rename (T : renamingType) :=
  Renaming.rename (Renaming.class T).

Section RenamingTheory.

Variable T : renamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (x : T) (n : name) (N : {fset name}).

Lemma renameA s1 s2 x : rename s1 (rename s2 x) = rename (s1 * s2) x.
Proof. by case: T s1 s2 x=> [? [? [? ?]] ?]. Qed.

Lemma rename1 x : rename 1 x = x.
Proof. by case: T x=> [? [? [? ?]]]. Qed.

Lemma renameK s : cancel (@rename T s) (@rename T s^-1).
Proof. by move=> x; rewrite renameA fperm_mulVs rename1. Qed.

Lemma renameKV s : cancel (@rename T s^-1) (rename s).
Proof. by move=> x; rewrite renameA fperm_mulsV rename1. Qed.

Lemma rename_inj s : injective (@rename T s).
Proof. exact: (can_inj (renameK s)). Qed.

End RenamingTheory.

Prenex Implicits renameA rename1 renameK renameKV rename_inj.

Definition finsupp (T : renamingType) (x : T) N :=
  Renaming.finsupp (@rename T) x N.

Definition finsupp2 (T : renamingType) (x : T) N :=
  Renaming.finsupp2 (@rename T) x N.

Definition minsupp (T : renamingType) (x : T) N :=
  Renaming.minsupp (@rename T) x N.

Definition minsupp2 (T : renamingType) (x : T) N :=
  Renaming.minsupp2 (@rename T) x N.

Section Support.

Variables T S : renamingType.

Implicit Types (s : {fperm name}) (x y : T) (f : T -> S) (N : {fset name}).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma finsupp_finsupp2 x N : finsupp x N -> finsupp2 x N.
Proof.
move=> fs n n' n_N n'_N; rewrite fs //.
apply: (fdisjoint_trans (fsubset_supp_fperm2 _ _)).
by rewrite !fdisjointUl fdisjoint0s !fdisjoint1s n_N n'_N.
Qed.

Lemma finsupp2_finsupp x N : finsupp2 x N -> finsupp x N.
Proof. apply: Renaming.finsupp2_finsupp; exact: renameA. Qed.

Lemma finsuppS x N1 N2 : fsubset N1 N2 -> finsupp x N1 -> finsupp x N2.
Proof.
move=> N1_sub_N2 x_N1 s s_N1; apply: x_N1.
rewrite !(fdisjointC (supp s)) in s_N1 *; exact: fdisjoint_trans s_N1.
Qed.

Lemma eq_in_rename N s1 s2 x :
  finsupp x N ->
  {in N, s1 =1 s2} ->
  rename s1 x = rename s2 x.
Proof.
move=> x_N e; apply: (canRL (renameKV s2)); rewrite renameA.
apply/x_N/fdisjointP=> n; rewrite mem_supp fpermM /=.
by rewrite (can2_eq (fpermKV s2) (fpermK _)); apply/contra=> /e ->.
Qed.

Lemma renameP N s x : finsupp x N -> rename s x = rename (fperm s N) x.
Proof.
move=> /eq_in_rename; apply=> n n_in; symmetry; apply/fpermE=> // n1 n2 _ _.
exact: fperm_inj.
Qed.

Lemma finsupp_rename x N s :
  finsupp x N -> finsupp (rename s x) (s @: N).
Proof.
move=> x_N s' dis; rewrite renameA.
apply: (eq_in_rename x_N) => n n_N; rewrite fpermM /=.
have {}n_N : s n \in s @: N by apply/imfsetP; eauto.
by apply/suppPn; apply: contraTN n_N => ?; rewrite (fdisjointP dis).
Qed.

Lemma minsupp_minsupp2 x N :
  finsupp x N ->
  minsupp x N ->
  minsupp2 x N.
Proof.
move=> fs ms n n' n_N fix_x.
have [//|n'_N] := boolP (n' \in N).
have fs' := @finsupp_rename _ _ (fperm2 n n') fs; rewrite fix_x in fs'.
have n_N': n \notin fperm2 n n' @: N.
  rewrite -{1}(fperm2R n n') mem_imfset_inj //; exact: fperm_inj.
have /fsubsetP/(_ _ n_N) := ms _ fs'; by rewrite (negbTE n_N').
Qed.

Lemma minsupp2_minsupp x N :
  finsupp x N ->
  minsupp2 x N ->
  minsupp x N.
Proof.
by move=> fs ms; apply: Renaming.minsupp2_minsupp.
Qed.

End Support.

Section RenameFunction.

Variables T S : renamingType.

Implicit Types (s : {fperm name}) (x y : T) (f : T -> S).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition rename_fun s f x := rename s (f (rename s^-1 x)).

Lemma rename_funP : Renaming.axioms rename_fun.
Proof.
split => [f|s1 s2 f]; apply: funE => x; rewrite /rename_fun.
- by rewrite fperm1V !rename1.
- by rewrite !renameA fperm_inv_mul.
Qed.

Definition fun_renamingMixin := RenamingMixin rename_funP.
Canonical fun_renamingType := RenamingType (T -> S) fun_renamingMixin.

Lemma rename_funE s f x : rename s f (rename s x) = rename s (f x).
Proof. by rewrite -{2}[x](renameK s). Qed.

Lemma finsupp_app (f : T -> S) (x : T) Nf Nx :
  finsupp f Nf ->
  finsupp x Nx ->
  finsupp (f x) (Nf :|: Nx).
Proof.
move=> fs_f fs_x s; rewrite fdisjointUr; case/andP=> s_f s_x.
by rewrite -rename_funE fs_x // fs_f //.
Qed.

End RenameFunction.

Module Nominal.

Section Axioms.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : Type.

Record axioms (r : {fperm name} -> T -> T) := Axioms {
  _ : Renaming.associative r;
  _ : forall x, exists N, Renaming.finsupp r x N;
}.

Lemma renamingAxioms r : axioms r -> Renaming.axioms r.
Proof.
case=> rA fs; split => // x; case: (fs x) => N; exact: Renaming.rename1.
Qed.

End Axioms.

Section Mixins.

Definition raw_mixin_of (T : renamingType) :=
  forall x : T, exists N, finsupp x N.

Record mixin_of T := Mixin {
  rename : {fperm name} -> T -> T;
  _ : axioms rename;
}.

Definition mixin_ofP T (mT : mixin_of T) : axioms (rename mT) :=
  let: Mixin _ ax := mT in ax.

Definition renamingMixin T (mT : mixin_of T) :=
  RenamingMixin (renamingAxioms (mixin_ofP mT)).

Definition nominalMixin T (mT : mixin_of T) :
  raw_mixin_of (Renaming.Pack (renamingMixin mT)) :=
  let: Mixin _ (Axioms _ ax) := mT in ax.

End Mixins.

Section ClassDef.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record class_of T := Class {
  base : Renaming.class_of T;
  mixin : raw_mixin_of (Renaming.Pack base);
}.
Local Coercion base : class_of >-> Renaming.class_of.

Structure type := Pack {sort; _ : class_of sort}.
Local Coercion sort : type >-> Sortclass.
Variables (T : Type) (cT : type).
Definition class := let: Pack _ c as cT' := cT return class_of cT' in c.
Definition clone c of phant_id class c := @Pack T c.
Let xT := let: Pack T _ := cT in T.
Notation xclass := (class : class_of xT).

Definition pack :=
  fun b bT m & phant_id (Renaming.class bT) b => Pack (@Class T b m).

(* Inheritance *)
Definition renamingType := @Renaming.Pack cT xclass.

End ClassDef.

Module Import Exports.
Coercion base : class_of >-> Renaming.class_of.
Coercion sort : type >-> Sortclass.
Coercion renamingMixin : mixin_of >-> Renaming.mixin_of.
Coercion renamingType : type >-> Renaming.type.
Canonical renamingType.
Coercion nominalMixin : mixin_of >-> raw_mixin_of.
Notation NominalMixin := Mixin.
Notation nominalType := type.
Notation NominalType T m := (@pack T _ _ m id).
Notation "[ 'nominalType' 'of' T 'for' cT ]" :=  (@clone T cT _ idfun)
  (at level 0, format "[ 'nominalType'  'of'  T  'for'  cT ]") : form_scope.
Notation "[ 'nominalType' 'of' T ]" := (@clone T _ _ id)
  (at level 0, format "[ 'nominalType'  'of'  T ]") : form_scope.
End Exports.

End Nominal.
Export Nominal.Exports.

Section NominalTheory.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.

Implicit Types x y : T.

Lemma nominalP x : exists N, finsupp x N.
Proof. by case: T x => [? [??]]. Qed.

End NominalTheory.

Module DecNominal.

Section Axioms.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record raw_axioms (T : renamingType) (names : T -> {fset name}) := RawAxioms {
  _ : forall x, finsupp2 x (names x);
  _ : forall x, minsupp2 x (names x);
}.

Record axioms T rename names := Axioms {
  _ : @Renaming.associative T rename;
  _ : forall x, Renaming.finsupp2 rename x (names x);
  _ : forall x, Renaming.minsupp2 rename x (names x);
}.

Lemma nominalAxioms T rename names :
  @axioms T rename names ->
  Nominal.axioms rename.
Proof.
case=> rA fs _; split => // x; exists (names x).
exact: Renaming.finsupp2_finsupp.
Qed.

End Axioms.

Section Mixins.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record raw_mixin_of (T : renamingType) := RawMixin {
  names : T -> {fset name};
  _ : raw_axioms names;
}.

Record mixin_of T := Mixin {
  rename_ : {fperm name} -> T -> T;
  names_ : T -> {fset name};
  _ : axioms rename_ names_;
}.

Definition mixin_ofP T (mT : mixin_of T) : axioms (rename_ mT) (names_ mT) :=
  let: Mixin _ _ ax := mT in ax.

Definition nominalMixin T (mT : mixin_of T) :=
  Nominal.Mixin (nominalAxioms (mixin_ofP mT)).

Lemma raw_axioms_of_mixin T (mT : mixin_of T) :
  @raw_axioms (Renaming.Pack (nominalMixin mT)) (names_ mT).
Proof.
case: mT => [r n [rA fs2 ms2]] /=.
have fs : forall x, Renaming.finsupp r x (n x).
  move=> x; exact: Renaming.finsupp2_finsupp.
split => // x; exact: Renaming.minsupp2_minsupp.
Qed.

Definition rawDecNominalMixin T (mT : mixin_of T) :
  raw_mixin_of (Renaming.Pack (nominalMixin mT)) :=
  RawMixin (raw_axioms_of_mixin mT).

End Mixins.

Section ClassDef.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record class_of T := Class {
  base_ord : Ord.class_of T;
  base_nom : Nominal.class_of T;
  mixin : raw_mixin_of (Renaming.Pack base_nom);
}.
Local Coercion base_ord : class_of >-> Ord.class_of.
Local Coercion base_nom : class_of >-> Nominal.class_of.

Structure type := Pack {sort; _ : class_of sort}.
Local Coercion sort : type >-> Sortclass.
Variables (T : Type) (cT : type).
Definition class := let: Pack _ c as cT' := cT return class_of cT' in c.
Definition clone c of phant_id class c := @Pack T c.
Let xT := let: Pack T _ := cT in T.
Notation xclass := (class : class_of xT).

Definition pack :=
  fun b_ord bT_ord & phant_id (Ord.class bT_ord) b_ord =>
  fun b_nom bT_nom & phant_id (Nominal.class bT_nom) b_nom =>
  fun m => Pack (@Class T b_ord b_nom m).

(* Inheritance *)
Definition eqType := @Equality.Pack cT xclass.
Definition choiceType := @Choice.Pack cT xclass.
Definition ordType := @Ord.Pack cT xclass.
Definition renamingType := @Renaming.Pack cT xclass.
Definition nominalType := @Nominal.Pack cT xclass.

End ClassDef.

Module Import Exports.
Coercion nominalMixin : mixin_of >-> Nominal.mixin_of.
Coercion base_ord : class_of >-> Ord.class_of.
Coercion base_nom : class_of >-> Nominal.class_of.
Coercion sort : type >-> Sortclass.
Coercion eqType : type >-> Equality.type.
Canonical eqType.
Coercion choiceType : type >-> Choice.type.
Canonical choiceType.
Coercion ordType : type >-> Ord.type.
Canonical ordType.
Coercion renamingType : type >-> Renaming.type.
Canonical renamingType.
Coercion nominalType : type >-> Nominal.type.
Canonical nominalType.
Notation decNominalType := type.
Coercion rawDecNominalMixin : mixin_of >-> raw_mixin_of.
Notation decNominalMixin := mixin_of.
Notation DecNominalRawMixin := RawMixin.
Notation DecNominalMixin := Mixin.
Notation DecNominalType T m := (@pack T _ _ id _ _ id m).
Notation "[ 'decNominalType' 'of' T 'for' cT ]" :=  (@clone T cT _ idfun)
  (at level 0, format "[ 'decNominalType'  'of'  T  'for'  cT ]") : form_scope.
Notation "[ 'decNominalType' 'of' T ]" := (@clone T _ _ id)
  (at level 0, format "[ 'decNominalType'  'of'  T ]") : form_scope.
End Exports.

End DecNominal.
Export DecNominal.Exports.

Definition names (T : decNominalType) :=
  DecNominal.names (DecNominal.mixin (DecNominal.class T)).

Section DecNominalTheory.

Variable T : decNominalType.

Implicit Types (s : {fperm name}) (x : T) (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma finsupp2_names x : finsupp2 x (names x).
Proof. by case: T x => [? [? [?? [? [??]]]]]. Qed.

Lemma finsupp_names x : finsupp x (names x).
Proof. apply: finsupp2_finsupp; exact: finsupp2_names. Qed.

Lemma minsupp2_names x : minsupp2 x (names x).
Proof. by case: T x => [? [? [?? [? [??]]]]]. Qed.

Lemma minsupp_names x : minsupp x (names x).
Proof.
apply: minsupp2_minsupp; [exact: finsupp_names|exact: minsupp2_names].
Qed.

Lemma mem_names n x (X : {fset name}) :
  (forall n', n' \notin X -> rename (fperm2 n n') x != x) ->
  n \in names x.
Proof.
move/(_ (fresh (names x :|: X)))=> h; move: (freshP (names x :|: X)).
rewrite in_fsetU negb_or=> /andP [P /h {h}].
by apply: contraNT=> Pn; apply/eqP; rewrite finsupp2_names.
Qed.

Lemma namesP n x :
  reflect (forall n', rename (fperm2 n n') x = x -> n' \in names x)
          (n \in names x).
Proof.
apply/(iffP idP); first by move=> n_in n'; apply: minsupp2_names.
by apply; rewrite fperm2xx rename1.
Qed.

(* TODO: Mark as deprecated *)
Lemma renameJ s x : fdisjoint (supp s) (names x) -> rename s x = x.
Proof. exact: finsupp_names. Qed.

Lemma names0P x : reflect (forall s, rename s x = x) (names x == fset0).
Proof.
apply/(iffP eqP).
  by move=> eq0 s; rewrite renameJ // eq0 fdisjointC fdisjoint0s.
move=> reE; apply/eqP; rewrite eqEfsubset fsub0set andbT.
apply/fsubsetP=> n inN; move: (reE (fperm2 n (fresh (names x)))).
by move/(minsupp2_names inN); apply/contraTT; rewrite freshP.
Qed.

Lemma eq_in_renameN s1 s2 x :
  {in names x, s1 =1 s2} ->
  rename s1 x = rename s2 x.
Proof. apply: eq_in_rename; exact: finsupp_names. Qed.

Lemma renamePN s x : rename s x = rename (fperm s (names x)) x.
Proof. apply: renameP; exact: finsupp_names. Qed.

(* FIXME: The variant [names_eqvar] below is more useful, but it requires
   declaring finite sets as a nominal set, and that requires this lemma. *)

Lemma names_rename s x : names (rename s x) = s @: names x.
Proof.
apply/(canRL (imfsetK (fpermKV s))); apply/eq_fset=> n.
rewrite (mem_imfset_can _ _ (fpermKV s) (fpermK s)).
apply/(sameP idP)/(iffP idP)=> Pn.
  apply/(@mem_names _ _ (names x :|: supp s))=> n'.
  rewrite in_fsetU negb_or=> /andP [n'_fresh /suppPn n'_fix].
  rewrite renameA -n'_fix -fperm2J fperm_mulsKV -renameA.
  rewrite (inj_eq (@rename_inj T s)); apply: contra n'_fresh=> /eqP.
  by apply/minsupp2_names.
apply/(@mem_names _ _ (names (rename s x) :|: supp s))=> n'.
rewrite in_fsetU negb_or=> /andP [n'_fresh /suppPn n'_fix].
rewrite -(inj_eq (@rename_inj T s)) renameA -(fperm_mulsKV s (_ * _)).
rewrite fperm2J n'_fix -renameA; apply: contra n'_fresh=> /eqP.
by apply/minsupp2_names.
Qed.

End DecNominalTheory.

Section NameNominal.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (n : name).

Definition name_rename s n := s n.

Definition name_names n := fset1 n.

Lemma name_renameP : DecNominal.axioms name_rename name_names.
Proof.
rewrite /name_rename /name_names; split.
- by move=> ???; rewrite fpermM.
- by move=> n'' n n'; rewrite !in_fset1 !(eq_sym _ n''); apply: fperm2D.
- by move=> n'' n n' /fset1P <-{n''}; rewrite in_fset1 fperm2L=> ->.
Qed.

Definition name_decNominalMixin :=
  DecNominalMixin name_renameP.
Canonical name_renamingType :=
  RenamingType name name_decNominalMixin.
Canonical name_nominalType :=
  Eval hnf in NominalType name name_decNominalMixin.
Canonical name_decNominalType :=
  Eval hnf in DecNominalType name name_decNominalMixin.

Lemma renamenE s n : rename s n = s n. Proof. by []. Qed.

Lemma namesnE n : names n = fset1 n.
Proof. by []. Qed.

Lemma namesnP n' n : reflect (n' = n) (n' \in names n).
Proof. rewrite in_fset1; exact/eqP. Qed.

End NameNominal.

Module DerRenamingType.

Import base.

Section RenamingType.

Open Scope fset_scope.

Variables T : indType.
Notation n := (Ind.Def.n T).
Notation D := (Ind.Def.decl T).
Variable sT : forall i, sig_class Renaming.sort (D i).

Implicit Types (x y : T) (n : name).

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
    Roll (Cons (ind_rename_aux s (sT i (constr xs)) (args xs)))) i.

(** FIXME: Why is this equality needed in 8.11? *)
Lemma ind_renameE s i xs :
  @ind_rename i s (Roll xs) =
  let xs' := fmap (fun j (x : T j) => (x, @ind_rename j s x)) xs in
  Roll (Cons (ind_rename_aux s (sT i (constr xs')) (args xs'))).
Proof. by rewrite /ind_rename recE. Qed.

Lemma ind_renameP i : Renaming.axioms (@ind_rename i).
Proof.
split.
- elim/indP: i / => i [j xs].
  rewrite !ind_renameE /=; congr (Roll (IndF.Cons _)) => /=.
  elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs => //=.
  + by move=> R As cAs IH [x xs] /=; rewrite {}IH rename1.
  + by move=> j As cAs IH [[x xP] xs] /=; rewrite {}IH xP.
- move=> s1 s2; elim/indP: i / => i [j xs].
  rewrite !ind_renameE /=; congr (Roll (IndF.Cons _)).
  elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs => //=.
  + by move=> R As cAs IH [x xs] /=; rewrite {}IH renameA.
  + by move=> j As cAs IH [[x xP] xs] /=; rewrite {}IH xP.
Qed.

End RenamingType.

Definition pack T :=
  [infer indType of T with Renaming.sort as sT n sorts D cD in
   @RenamingMixin _ _ (@ind_renameP sT cD (Ind.idx sT))].

End DerRenamingType.

Notation "[ 'derive' 'nored' 'renamingMixin' 'for' T ]" :=
  (@DerRenamingType.pack T _ id _ _ _ _ _ _ id _ id _ id)
  (at level 0) : form_scope.

Ltac derive_renamingMixin T :=
  match eval hnf in [derive nored renamingMixin for T] with
  | @EqMixin _ ?op ?opP =>
    let op := eval unfold DerRenamingType.ind_rename,
              DerRenamingType.ind_rename_aux in op in
    let op := eval deriving_compute in op in
    exact (@RenamingMixin T op opP)
  end.

Notation "[ 'derive' 'renamingMixin' 'for' T ]" :=
  (ltac:(derive_renamingMixin T))
  (at level 0) : form_scope.

(* TODO: Make this work on top of derived instance above *)

Module DerDecNominalType.

Import base.

Section DecNominalType.

Open Scope fset_scope.

Variables T : indType.
Notation n := (Ind.Def.n T).
Notation D := (Ind.Def.decl T).
Variable sT : forall i, sig_class DecNominal.sort (D i).

Implicit Types (x y : T) (n : name).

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
    Roll (Cons (ind_rename_aux s (sT i (constr xs)) (args xs)))) i.

(** FIXME: Why is this equality needed in 8.11? *)
Lemma ind_renameE s i xs :
  @ind_rename i s (Roll xs) =
  let xs' := fmap (fun j (x : T j) => (x, @ind_rename j s x)) xs in
  Roll (Cons (ind_rename_aux s (sT i (constr xs')) (args xs'))).
Proof. by rewrite /ind_rename recE. Qed.

Definition ind_names_aux :=
  arity_rec
    _ (fun As => hlist' (type_of_arg (T *F (fun _ => {fset name}))) As
                 -> {fset name})
    (fun _ => fset0)
    (fun (R : decNominalType) As loop args => @names R args.(hd) :|: loop args.(tl))
    (fun i As loop args => args.(hd).2 :|: loop args.(tl)).

Definition ind_names : forall i, T i -> {fset name} :=
  rec (fun i xs => ind_names_aux (sT i (constr xs)) (args xs)).

Lemma ind_namesE i xs :
  @ind_names i (Roll xs) =
  let xs' := fmap (fun j (x : T j) => (x, @ind_names j x)) xs in
  ind_names_aux (sT i (constr xs')) (args xs').
Proof. by rewrite /ind_names recE. Qed.

Lemma ind_renameP i : DecNominal.axioms (@ind_rename i) (@ind_names i).
Proof.
split.
- move=> s1 s2; elim/indP: i / => i [j xs].
  rewrite !ind_renameE /=; congr (Roll (IndF.Cons _)).
  elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs => //=.
  + by move=> R As cAs IH [x xs] /=; rewrite {}IH renameA.
  + by move=> j As cAs IH [[x xP] xs] /=; rewrite {}IH xP.
- move=> x n n'; elim/indP: i / x => i [j xs].
  rewrite !ind_renameE !ind_namesE => /= Hn Hn'.
  do 2![apply: congr1]=> /=.
  elim/arity_ind: {j} (nth_fin j) / (hnth _ j) xs Hn Hn'=> //=.
  + move=> R As cAs IH [x xs] /=.
    rewrite !in_fsetU /=; case/norP=> n_args n_rargs.
    case/norP=> n'_args n'_rargs.
    by rewrite finsupp2_names // IH.
  + move=> j a ac IH [[x xP] xs] /=.
    rewrite !in_fsetU /=; case/norP=> n_args n_rargs.
    case/norP=> n'_args n'_rargs.
    by rewrite xP // IH.
- move=> x n n'; elim/indP: i / x => i [j xs].
  rewrite !ind_renameE !ind_namesE /=.
  move=> Hn /Roll_inj/IndF.inj /= Hxs.
  elim/arity_ind: {j} _ / (hnth _ j) xs Hn Hxs=> //=.
  + move=> R As cAs IH [x xs] /= Hn [Hx Hxs].
    case/fsetUP: Hn=> Hn.
      apply/fsetUP; left; exact: minsupp2_names Hn Hx.
    by apply/fsetUP; right; apply: IH.
  + move=> j As cAs IH [[x xP] xs] /= Hn [Hx Hxs].
    case/fsetUP: Hn=> Hn.
      apply/fsetUP; left; exact: xP Hn Hx.
    by apply/fsetUP; right; apply: IH.
Qed.

End DecNominalType.

Definition pack T :=
  [infer indType of T with DecNominal.sort as sT n sorts D cD in
   @DecNominalMixin _ _ _ (@ind_renameP sT cD (Ind.idx sT))].

End DerDecNominalType.

Notation "[ 'derive' 'nored' 'decNominalMixin' 'for' T ]" :=
  (@DerDecNominalType.pack T _ id _ _ _ _ _ _ id _ id _ id)
  (at level 0) : form_scope.

Ltac derive_decNominalMixin T :=
  match eval hnf in [derive nored decNominalMixin for T] with
  | @EqMixin _ ?op ?opP =>
    let op := eval unfold DerDecNominalType.ind_rename,
              DerDecNominalType.ind_rename_aux,
              DerDecNominalType.ind_names,
              DerDecNominalType.ind_names_aux in op in
    let op := eval deriving_compute in op in
    exact (@DecNominalMixin T op opP)
  end.

Notation "[ 'derive' 'decNominalMixin' 'for' T ]" :=
  (ltac:(derive_decNominalMixin T))
  (at level 0) : form_scope.

Module TrivialNominal.

Section ClassDef.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record mixin_of (T : renamingType) := Mixin {
  _ : forall s (x : T), rename s x = x
}.

Record class_of T :=
  Class {base : Nominal.class_of T; mixin : mixin_of (Renaming.Pack base)}.
Local Coercion base : class_of >-> Nominal.class_of.

Structure type := Pack {sort; _ : class_of sort}.
Local Coercion sort : type >-> Sortclass.
Variables (T : Type) (cT : type).
Definition class := let: Pack _ c as cT' := cT return class_of cT' in c.
Definition clone c of phant_id class c := @Pack T c.
Let xT := let: Pack T _ := cT in T.
Notation xclass := (class : class_of xT).

Definition pack b0 (m0 : mixin_of (@Nominal.Pack T b0)) :=
  fun bT b & phant_id (Nominal.class bT) b =>
  fun    m & phant_id m0 m => Pack (@Class T b m).

(* Inheritance *)
Definition renamingType := @Renaming.Pack cT xclass.
Definition nominalType := @Nominal.Pack cT xclass.

End ClassDef.

Module Import Exports.
Coercion base : class_of >-> Nominal.class_of.
Coercion mixin : class_of >-> mixin_of.
Coercion sort : type >-> Sortclass.
Coercion renamingType : type >-> Renaming.type.
Canonical renamingType.
Coercion nominalType : type >-> Nominal.type.
Canonical nominalType.
Notation trivialNominalType := type.
Notation trivialNominalMixin := mixin_of.
Notation TrivialNominalMixin := Mixin.
Notation TrivialNominalType T m := (@pack T _ m _ _ id _ id).
Notation "[ 'trivialNominalType' 'for' T ]" :=
  (TrivialNominalType T (@TrivialNominalMixin [renamingType of T]
                                              (fun _ _ => erefl)))
  (at level 0, format "[ 'trivialNominalType'  'for'  T ]").
Notation "[ 'trivialNominalType' 'of' T 'for' cT ]" :=  (@clone T cT _ idfun)
  (at level 0, format "[ 'trivialNominalType'  'of'  T  'for'  cT ]")
  : form_scope.
Notation "[ 'trivialNominalType' 'of' T ]" := (@clone T _ _ id)
  (at level 0, format "[ 'trivialNominalType'  'of'  T ]") : form_scope.
End Exports.

End TrivialNominal.
Export TrivialNominal.Exports.

Module TrivialDecNominal.

Section ClassDef.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record class_of T := Class {
  base : DecNominal.class_of T;
  mixin : TrivialNominal.mixin_of (Renaming.Pack base);
}.
Local Coercion base : class_of >-> DecNominal.class_of.

Structure type := Pack {sort; _ : class_of sort}.
Local Coercion sort : type >-> Sortclass.
Variables (T : Type) (cT : type).
Definition class := let: Pack _ c as cT' := cT return class_of cT' in c.
Definition clone c of phant_id class c := @Pack T c.
Let xT := let: Pack T _ := cT in T.
Notation xclass := (class : class_of xT).

Definition pack b0 (m0 : TrivialNominal.mixin_of (@DecNominal.Pack T b0)) :=
  fun bT b & phant_id (DecNominal.class bT) b =>
  fun    m & phant_id m0 m => Pack (@Class T b m).

(* Inheritance *)
Definition eqType := @Equality.Pack cT xclass.
Definition choiceType := @Choice.Pack cT xclass.
Definition ordType := @Ord.Pack cT xclass.
Definition renamingType := @Renaming.Pack cT xclass.
Definition nominalType := @Nominal.Pack cT xclass.
Definition decNominalType := @DecNominal.Pack cT xclass.
Definition trivialNominalType :=
  @TrivialNominal.Pack cT (@TrivialNominal.Class _ xclass (mixin xclass)).


End ClassDef.

Module Import Exports.
Coercion base : class_of >-> DecNominal.class_of.
Coercion mixin : class_of >-> TrivialNominal.mixin_of.
Coercion sort : type >-> Sortclass.
Coercion eqType : type >-> Equality.type.
Canonical eqType.
Coercion choiceType : type >-> Choice.type.
Canonical choiceType.
Coercion ordType : type >-> Ord.type.
Canonical ordType.
Coercion renamingType : type >-> Renaming.type.
Canonical renamingType.
Coercion nominalType : type >-> Nominal.type.
Canonical nominalType.
Coercion decNominalType : type >-> DecNominal.type.
Canonical decNominalType.
Coercion trivialNominalType : type >-> TrivialNominal.type.
Canonical trivialNominalType.
Notation trivialDecNominalType := type.
Notation TrivialDecNominalType T m := (@pack T _ m _ _ id _ id).
Notation "[ 'trivialDecNominalType' 'for' T ]" :=
  (TrivialDecNominalType T (@TrivialNominalMixin [renamingType of T]
                                              (fun _ _ => erefl)))
  (at level 0, format "[ 'trivialDecNominalType'  'for'  T ]").
Notation "[ 'trivialDecNominalType' 'of' T 'for' cT ]" :=  (@clone T cT _ idfun)
  (at level 0, format "[ 'trivialDecNominalType'  'of'  T  'for'  cT ]")
  : form_scope.
Notation "[ 'trivialDecNominalType' 'of' T ]" := (@clone T _ _ id)
  (at level 0, format "[ 'trivialDecNominalType'  'of'  T ]") : form_scope.
End Exports.

End TrivialDecNominal.
Export TrivialDecNominal.Exports.

Section DefTrivialDecNominal.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable (T : Type).

Implicit Types (s : {fperm name}) (x : T).

Definition trivial_rename s x := x.

Definition trivial_names x : {fset name} := fset0.

Lemma trivialDecNominalAxioms : DecNominal.axioms trivial_rename trivial_names.
Proof. by split. Qed.

Definition TrivialDecNominalMixin :=
  DecNominalMixin trivialDecNominalAxioms.

End DefTrivialDecNominal.

Definition unit_decNominalMixin := TrivialDecNominalMixin unit.
Canonical unit_renamingType :=
  Eval hnf in RenamingType unit unit_decNominalMixin.
Canonical unit_nominalType :=
  Eval hnf in NominalType unit unit_decNominalMixin.
Canonical unit_decNominalType :=
  Eval hnf in DecNominalType unit unit_decNominalMixin.
Canonical unit_trivialNominalType :=
  Eval hnf in [trivialNominalType for unit].
Canonical unit_trivialDecNominalType :=
  Eval hnf in [trivialDecNominalType for unit].

Definition bool_decNominalMixin := TrivialDecNominalMixin bool.
Canonical bool_renamingType :=
  Eval hnf in RenamingType bool bool_decNominalMixin.
Canonical bool_nominalType :=
  Eval hnf in NominalType bool bool_decNominalMixin.
Canonical bool_decNominalType :=
  Eval hnf in DecNominalType bool bool_decNominalMixin.
Canonical bool_trivialNominalType :=
  Eval hnf in [trivialNominalType for bool].
Canonical bool_trivialDecNominalType :=
  Eval hnf in [trivialDecNominalType for bool].

Definition nat_decNominalMixin := TrivialDecNominalMixin nat.
Canonical nat_renamingType :=
  Eval hnf in RenamingType nat nat_decNominalMixin.
Canonical nat_nominalType :=
  Eval hnf in NominalType nat nat_decNominalMixin.
Canonical nat_decNominalType :=
  Eval hnf in DecNominalType nat nat_decNominalMixin.
Canonical nat_trivialNominalType :=
  Eval hnf in [trivialNominalType for nat].
Canonical nat_trivialDecNominalType :=
  Eval hnf in [trivialDecNominalType for nat].

Definition string_decNominalMixin := TrivialDecNominalMixin string.
Canonical string_renamingType :=
  Eval hnf in RenamingType string string_decNominalMixin.
Canonical string_nominalType :=
  Eval hnf in NominalType string string_decNominalMixin.
Canonical string_decNominalType :=
  Eval hnf in DecNominalType string string_decNominalMixin.
Canonical string_trivialNominalType :=
  Eval hnf in [trivialNominalType for string].
Canonical string_trivialDecNominalType :=
  Eval hnf in [trivialDecNominalType for string].

Section TrivialNominalTheory.

Lemma renameT (T : trivialNominalType) s (x : T) : rename s x = x.
Proof. by case: T x => [? [[? ? []]]]. Qed.

Lemma namesT (T : trivialDecNominalType) (x : T) : names x = fset0.
Proof. apply/eqP/names0P=> s; exact: renameT. Qed.

End TrivialNominalTheory.

Ltac generalize_in t x k :=
  let F := fresh "F" in
  let H := fresh "H" in
  let Tx := type of x in
  let Tt := type of t in
  evar (F : Tx -> Tt);
  assert (H : t = t); [
    revert x;
    match goal with
    | |- forall x, @?g x = _ =>
      instantiate (F := g)
    end;
    reflexivity|];
  let T := eval unfold F in F in
  clear F;
  clear H;
  k T.

Class Equivariant (T : renamingType) (x : T) :=
  equivariantP : finsupp x fset0.

Class HasFinSupp (T : renamingType) (x : T) :=
  has_finsuppP : exists N, finsupp x N.

Lemma funER (T S : renamingType) s (f g : T -> S) :
  (forall x, f (rename s x) = g (rename s x)) <->
  f = g.
Proof.
split => [|-> //].
move=> efg; apply/funE => x; by rewrite -[x](renameKV s) efg.
Qed.

Lemma eqvfunP (T S : renamingType) (f : T -> S) :
  finsupp f fset0 <->
  forall s x, f (rename s x) = rename s (f x).
Proof.
split.
  by move=> fs_f s x; rewrite -{1}(fs_f s) ?fdisjoints0 // rename_funE.
move=> fs_f s _.
by apply/(funER s) => x; rewrite rename_funE fs_f.
Qed.

Lemma eqvfun2P (T S R : renamingType) (f : T -> S -> R) :
  finsupp f fset0 <->
  forall s x y, f (rename s x) (rename s y) = rename s (f x y).
Proof.
rewrite eqvfunP; split.
  by move=> eq_f s x y; rewrite eq_f rename_funE.
move=> eq_f s x; apply/funE => y.
by rewrite -[y](renameKV s) eq_f rename_funE.
Qed.

Lemma eqvfun3P (T S R W : renamingType) (f : T -> S -> R -> W) :
  finsupp f fset0 <->
  forall s x y z,
  f (rename s x) (rename s y) (rename s z) = rename s (f x y z).
Proof.
rewrite eqvfun2P; split.
  by move=> eq_f s x y z; rewrite eq_f rename_funE.
move=> eq_f s x y; apply/funE => z.
by rewrite -[z](renameKV s) eq_f rename_funE.
Qed.

Section ProdRenamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : renamingType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Definition prod_rename s p := (rename s p.1, rename s p.2).

Lemma prod_renameP : Renaming.axioms prod_rename.
Proof.
rewrite /prod_rename; split.
- by case=> ??; rewrite /= !rename1.
- by move=> ?? [x y]; rewrite !renameA.
Qed.

Definition prod_renamingMixin := RenamingMixin prod_renameP.
Canonical prod_renamingType :=
  Eval hnf in RenamingType (T * S) prod_renamingMixin.

Lemma renamepE s p : rename s p = (rename s p.1, rename s p.2).
Proof. by []. Qed.

#[global]
Instance pair_equivariant : Equivariant (@pair T S).
Proof. by apply/eqvfun2P. Qed.

#[global]
Instance fst_equivariant : Equivariant (@fst T S).
Proof. by rewrite /Equivariant; apply/eqvfunP => s [x y]. Qed.

#[global]
Instance snd_equivariant : Equivariant (@snd T S).
Proof. by rewrite /Equivariant; apply/eqvfunP => s [x y]. Qed.

End ProdRenamingType.

#[global]
Instance curry_equivariant (T S R : renamingType) (f : T -> S -> R) :
  Equivariant (fun p => f (fst p) (snd p)) ->
  Equivariant f | 2.
Proof.
by move=> /eqvfunP eq_f; apply/eqvfun2P => s x y; rewrite (eq_f s (x, y)).
Qed.

#[global]
Instance app_equivariant (T S R : renamingType)
  (f : T -> S -> R) (g : T -> S) :
  Equivariant f ->
  Equivariant g ->
  Equivariant (fun x => f x (g x)).
Proof.
move=> /eqvfun2P eq_f /eqvfunP eq_g; apply/eqvfunP => s x.
by rewrite eq_g eq_f.
Qed.

#[global]
Instance const_has_finsupp (T : renamingType) (S : nominalType) (x : S) :
  HasFinSupp (fun _ : T => x).
Proof.
have [N xP] := nominalP x; exists N => s dis.
by apply/funE => y; rewrite -[x in RHS](xP s).
Qed.

#[global]
Instance equivariant_has_finsupp (T : renamingType) (x : T) :
  Equivariant x -> HasFinSupp x | 3.
Proof. by move=> ?; exists fset0. Qed.

#[global]
Instance curry_has_finsupp (T S R : renamingType) (f : T -> S -> R) :
  HasFinSupp (fun p => f (fst p) (snd p)) ->
  HasFinSupp f.
Proof.
case=> N fP; exists N => s dis.
apply/funE => x; apply/funE => y.
pose p := (x, y).
by rewrite -[x]/(p.1) -[y]/(p.2) -[f p.1 p.2]/((fun p => f p.1 p.2) p) -(fP s).
Qed.

#[global]
Instance app_has_finsupp (T S R : renamingType)
  (f : T -> S -> R) (g : T -> S) :
  HasFinSupp f ->
  HasFinSupp g ->
  HasFinSupp (fun x => f x (g x)).
Proof.
case=> Nf fP; case=> Ng gP.
exists (Nf :|: Ng)%fset => s; rewrite fdisjointUr.
case/andP => dis_f dis_g; apply/funE => x.
rewrite -[in RHS](fP s) // -[in RHS](gP s) //.
by rewrite -[x](renameKV s) !rename_funE.
Qed.

Section ProdNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : nominalType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Lemma prod_nominalMixin : Nominal.raw_mixin_of [renamingType of T * S].
Proof.
case=> x y; have [Nx xP] := nominalP x; have [Ny yP] := nominalP y.
exists (Nx :|: Ny) => s /=.
by rewrite fdisjointUr renamepE; case/andP => /xP -> /yP ->.
Qed.

Canonical prod_nominalType :=
  Eval hnf in NominalType (T * S) prod_nominalMixin.

End ProdNominalType.

Section ProdDecNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : decNominalType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Definition prod_names p := names p.1 :|: names p.2.

Lemma prod_namesP : DecNominal.raw_axioms prod_names.
Proof.
rewrite /prod_names; split.
- by move=> [x y] ?? /=; rewrite /= 2!in_fsetU 2!negb_or=>
  /andP [??] /andP [??]; rewrite !renamepE 2?finsupp2_names.
- by move=> [x y] ??; rewrite !in_fsetU /= !renamepE /=
  => /orP /= [h_in|h_in] [??]; apply/orP; [left|right];
  apply: (minsupp2_names h_in).
Qed.

Definition prod_decNominalMixin := DecNominalRawMixin prod_namesP.
Canonical prod_decNominalType :=
  Eval hnf in DecNominalType (T * S) prod_decNominalMixin.

Lemma namespE p : names p = names p.1 :|: names p.2.
Proof. by []. Qed.

End ProdDecNominalType.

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

Notation "{ 'fsfun'  T }" := (fsfun_of (Phant T)).
Implicit Types (fs_f : {fsfun T -> S}).

Lemma fsfun_val_inj : injective fsfun_val.
Proof.
case=> [f fP] [g gP] /= e_fg; rewrite e_fg in fP gP *.
by rewrite (PropI fP gP).
Qed.

Lemma rename_fsfun_subproof s fs_f :
  exists N, finsupp (rename s (fsfun_val fs_f)) N.
Proof.
case: fs_f => [f [N fs]]; exists (s @: N); exact: finsupp_rename.
Qed.

Definition rename_fsfun s fs_f :=
  FSFun (rename_fsfun_subproof s fs_f).

Lemma rename_fsfunP : Nominal.axioms rename_fsfun.
Proof.
split.
- move=> s1 s2 f; apply: fsfun_val_inj => /=; exact: renameA.
- case=> [f [N fs]]; exists N => s dis; apply: fsfun_val_inj => /=.
  exact: fs dis.
Qed.

Definition fsfun_nominalMixin :=
  NominalMixin rename_fsfunP.
Canonical fsfun_renamingType :=
  RenamingType fsfun fsfun_nominalMixin.
Canonical fsfun_nominalType :=
  Eval hnf in NominalType fsfun fsfun_nominalMixin.
Canonical fsfun_of_renamingType :=
  RenamingType {fsfun T -> S} fsfun_nominalMixin.
Canonical fsfun_of_nominalType :=
  Eval hnf in NominalType {fsfun T -> S} fsfun_nominalMixin.

End FSFun.

Section SeqRenamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : renamingType.
Implicit Type (xs : seq T).

Definition seq_rename s xs := map (rename s) xs.

Lemma seq_renameP : Renaming.axioms seq_rename.
Proof.
rewrite /seq_rename; split.
- move=> xs; rewrite -[RHS]map_id; apply: eq_map => x.
  by rewrite rename1.
- by move=> ???; rewrite -map_comp (eq_map (@renameA T _ _)).
Qed.

Definition seq_renamingMixin := RenamingMixin seq_renameP.
Canonical seq_renamingType := RenamingType (seq T) seq_renamingMixin.

Lemma renamesE s xs : rename s xs = map (rename s) xs.
Proof. by []. Qed.

End SeqRenamingType.

Section SeqNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Implicit Type (xs : seq T).

Lemma seq_nominalMixin : Nominal.raw_mixin_of [renamingType of seq T].
Proof.
elim=> [|x xs [Nxs IH]]; first by exists fset0.
have [Nx xP] := nominalP x; exists (Nx :|: Nxs).
move=> s; rewrite fdisjointUr; case/andP => s_x s_xs.
by rewrite -[in RHS](IH _ s_xs) -[in RHS](xP _ s_x).
Qed.

Canonical seq_nominalType :=
  Eval hnf in NominalType (seq T) seq_nominalMixin.

End SeqNominalType.

Section SeqDecNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalType.
Implicit Type (xs : seq T).

Definition seq_names xs := \bigcup_(x <- xs) names x.

Lemma seq_namesP : DecNominal.raw_axioms seq_names.
Proof.
rewrite /seq_names; split.
- move=> xs n n' h1 h2.
  have h: forall n x, n \notin seq_names xs -> x \in xs -> n \notin names x.
    move=> {n' h1 h2} n x Pn /seq_tnthP [i ->]; apply: contra Pn.
    rewrite /seq_names big_tnth; move: n; apply/fsubsetP.
    apply/bigcup_sup=> //; exact: mem_index_enum.
  rewrite renamesE -[in RHS](map_id xs); apply/eq_in_map=> x Px.
  by apply finsupp2_names; eauto.
- move=> xs n n'; rewrite big_tnth => /bigcup_finP [i _ Pin e].
  suff e': rename (fperm2 n n') (tnth (in_tuple xs) i) = tnth (in_tuple xs) i.
    move: {e e'} n' (minsupp2_names Pin e'); apply/fsubsetP.
    apply/bigcup_sup=> //; exact: mem_index_enum.
  rewrite (tnth_nth (tnth (in_tuple xs) i)) /=.
  by move: {Pin} i (tnth _ _)=> [i Pi] /= x; rewrite -{2}e {e} (nth_map x).
Qed.

Definition seq_decNominalMixin := DecNominalRawMixin seq_namesP.
Canonical seq_decNominalType :=
  Eval hnf in DecNominalType (seq T) seq_decNominalMixin.

Lemma namessP n xs :
  reflect (exists2 x, x \in xs & n \in names x) (n \in names xs).
Proof.
rewrite {2}/names/=/seq_names; apply/(iffP idP).
  rewrite big_tnth=> /bigcupP [i _]; eexists; eauto.
  exact/mem_tnth.
move=> [x /(tnthP (in_tuple xs)) [i {x}->]].
by rewrite big_tnth; move: n; apply/fsubsetP/bigcup_sup.
Qed.

Lemma namessE xs :
  names xs = foldr fsetU fset0 [seq names x | x <- xs].
Proof.
rewrite {1}/names /= /seq_names; elim: xs=> [|x xs IH].
  by rewrite big_nil.
by rewrite big_cons IH.
Qed.

Global Instance nth_eqvar : Equivariant (@nth T).
Proof.
apply/eqvfun3P => s d xs n; rewrite !renamesE.
have [in_xs|nin] := boolP (n < size xs); first by rewrite (nth_map d).
by rewrite -leqNgt in nin; rewrite 2?nth_default // size_map.
Qed.

Global Instance nil_eqvar : Equivariant (@nil T).
Proof. by []. Qed.

Global Instance cons_eqvar : Equivariant (@cons T).
Proof. by apply/eqvfun2P. Qed.

Global Instance cat_eqvar : Equivariant (@cat T).
Proof. by apply/eqvfun2P=> s xs ys; rewrite 2!renamesE -map_cat. Qed.

Global Instance size_eqvar : Equivariant (@size T).
Proof. by apply/eqvfunP=> s xs; rewrite renamesE size_map. Qed.

Lemma namess1 x xs : names (x :: xs) = names x :|: names xs.
Proof. by rewrite 2!namessE. Qed.

Global Instance nseq_eqvar: Equivariant (@nseq T).
Proof.
by apply/eqvfun2P=> s k v; rewrite renameT renamesE map_nseq.
Qed.

Lemma names_nseq k x : names (nseq k x) = if 0 < k then names x else fset0.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP=> n.
  by case/namessP=> [x' /nseqP [-> ->]].
case: ifP=> gt_0; last by rewrite in_fset0.
move=> n_x; apply/namessP; exists x=> //.
by apply/nseqP; split.
Qed.

Global Instance take_eqvar : Equivariant (@take T).
Proof.
by apply/eqvfun2P=> s k xs; rewrite renameT renamesE -map_take.
Qed.

Global Instance drop_eqvar : Equivariant (@drop T).
Proof.
by apply/eqvfun2P=> s k xs; rewrite renameT renamesE -map_drop.
Qed.

End SeqDecNominalType.

Global Instance map_eqvar (T S : decNominalType) : Equivariant (@map T S).
Proof.
apply/eqvfun2P=> s f xs; rewrite renamesE -map_comp.
by elim: xs => [|x xs IH] //=; rewrite rename_funE IH.
Qed.

Section SumNominalType.

Variable T S : decNominalType.

Implicit Types (x y : T + S).

Definition sum_rename s x :=
  match x with
  | inl x => inl (rename s x)
  | inr x => inr (rename s x)
  end.

Definition sum_names x :=
  match x with
  | inl x => names x
  | inr x => names x
  end.

Lemma sum_renameP : DecNominal.axioms sum_rename sum_names.
Proof.
split.
- by move=> ?? [x|x] //=; rewrite renameA.
- by move=> [x|x] ?? //= => /finsupp2_names h /h ->.
- by move=> [x|x] ?? /minsupp2_names Pin [/Pin ?].
Qed.

Definition sum_decNominalMixin := DecNominalMixin sum_renameP.
Canonical sum_renamingType :=
  Eval hnf in RenamingType (T + S) sum_decNominalMixin.
Canonical sum_nominalType :=
  Eval hnf in NominalType (T + S) sum_decNominalMixin.
Canonical sum_decNominalType :=
  Eval hnf in DecNominalType (T + S) sum_decNominalMixin.

End SumNominalType.

Section OptionNominalType.

Variable T : decNominalType.
Implicit Type x : option T.

Definition option_rename s x := omap (rename s) x.

Definition option_names x :=
  match x with
  | Some x => names x
  | None => fset0
  end.

Lemma option_renameP : DecNominal.axioms option_rename option_names.
Proof.
split.
- by move=> ?? [x|] //=; rewrite renameA.
- by move=> [x|] ?? //= => /finsupp2_names h /h ->.
- by move=> [x|] ?? // /minsupp2_names Pin [/Pin ?].
Qed.

Definition option_decNominalMixin := DecNominalMixin option_renameP.
Canonical option_renamingType :=
  Eval hnf in RenamingType (option T) option_decNominalMixin.
Canonical option_nominalType :=
  Eval hnf in NominalType (option T) option_decNominalMixin.
Canonical option_decNominalType :=
  Eval hnf in DecNominalType (option T) option_decNominalMixin.

Lemma renameoE s x : rename s x = omap (rename s) x.
Proof. by []. Qed.

Global Instance Some_eqvar : Equivariant (@Some T).
Proof. exact/eqvfunP. Qed.

Global Instance None_eqvar : Equivariant (@None T).
Proof. by []. Qed.

Global Instance isSome_eqvar : Equivariant (@isSome T).
Proof. by apply/eqvfunP => s [?|]. Qed.



Global Instance match_option_eqvar
  π (x1 x2 : option S') b11 b12 b21 b22 :
  nomR π x1 x2 ->
  nomR π b11 b12 ->
  nomR π b21 b22 ->
  nomR π
       match x1 with
       | Some x => b11 x : S
       | None => b21
       end
       match x2 with
       | Some x => b12 x
       | None => b22
       end | 2.
Proof. move=> <- ??; case: x1=> * /=; finsupp. Qed.

End OptionNominalType.

Global Instance obind_eqvar (T' S' : nominalType) : {eqvar (@obind T' S')}.
Proof. by move=> s f g fg [x|] _ <- //=; apply: fg. Qed.

Global Instance oapp_eqvar (T' S' : nominalType) : {eqvar (@oapp T' S')}.
Proof. by move=> s f g fg ??? [x|] _ <- //=; finsupp. Qed.

Global Instance omap_eqvar (T' S' : nominalType) : {eqvar (@omap T' S')}.
Proof. by move=> s f g fg [x|] /= y <- //=; finsupp. Qed.

Section OptionTrivial.

Variable T' : trivialNominalType.

Let trivial_rename : forall s (x : option T'), rename s x = x.
Proof. by move=> s [x|]; rewrite renameoE //= renameT. Qed.

Canonical option_trivialNominalType :=
  TrivialNominalType (option T') (TrivialNominalMixin trivial_rename).

End OptionTrivial.

Global Instance pmap_eqvar (T' S' : nominalType) : {eqvar (@pmap T' S')}.
Proof.
by move=> s f g fg xs _ <-; elim: xs => [|x xs IH] //=; finsupp.
Qed.

Section SetNominalType.

Variable T' : nominalType.

Implicit Type X : {fset T'}.

Definition fset_rename s X := rename s @: X.

Definition fset_names X := \bigcup_(x <- X) names x.

Lemma fset_renameP : Nominal.axioms fset_rename fset_names.
Proof.
rewrite /fset_rename /fset_names; split.
- by move=> *; rewrite -imfset_comp; apply/eq_imfset/renameA.
- move=> n n' X Pn Pn'; rewrite -[in RHS](imfset_id X).
  apply: eq_in_imfset=> x x_in; apply: renameJ.
  apply/fdisjointP=> n'' /(fsubsetP (fsubset_supp_fperm2 n n')).
  have sub: fsubset (names x) (fset_names X).
    case/seq_tnthP: x_in=> [/= i ->]; rewrite /fset_names big_tnth.
    by apply/(@bigcup_sup _ _ _ _ _ (fun x => names _)).
  by case/fset2P=> ->; [move: Pn|move: Pn']; apply: contra; [move: n|move: n'];
  apply/fsubsetP.
- move=> n n' X; rewrite big_tnth => /bigcup_finP [i _ Pi] e.
  have {i Pi} [x x_in Pn] : exists2 x, x \in X & n \in names x.
    by eexists; eauto; apply: mem_tnth.
  move: x_in Pn; rewrite -{1}e => /imfsetP [y Py ->]; rewrite names_rename.
  rewrite (mem_imfset_can _ _ (fpermK _) (fpermKV _)) fperm2V fperm2L.
  case/seq_tnthP: Py=> [{}y ->]; move: {e} n'; apply/fsubsetP.
  by apply/(@bigcup_sup _ _ _ _ _ (fun x => names _)).
Qed.

Definition fset_nominalMixin := NominalMixin fset_renameP.
Canonical fset_nominalType :=
  Eval hnf in NominalType (FSet.fset_type T') fset_nominalMixin.
Canonical fset_of_nominalType := Eval hnf in [nominalType of {fset T'}].

Lemma renamefsE s X : rename s X = rename s @: X.
Proof. by []. Qed.

Lemma namesfsE X : names X = \bigcup_(x <- X) names x.
Proof. by []. Qed.

Lemma namesfsP n X : reflect (exists2 x, x \in X & n \in names x)
                             (n \in names X).
Proof.
rewrite namesfsE big_tnth; apply/(iffP (bigcup_finP _ _ _)).
  by move=> [i _ Pi]; eexists; eauto; apply/mem_tnth.
by case=> [x /seq_tnthP [/= i ->]]; eexists; eauto.
Qed.

Lemma namesfsPn n X : reflect (forall x, x \in X -> n \notin names x)
                              (n \notin names X).
Proof.
apply/(iffP idP).
  by move=> Pn x Px; apply: contra Pn=> Pn; apply/namesfsP; eauto.
by move=> P; apply/namesfsP=> - [x /P/negbTE ->].
Qed.

Lemma namesfsU X Y : names (X :|: Y) = names X :|: names Y.
Proof. by rewrite namesfsE bigcup_fsetU. Qed.

Lemma namesfs_subset X Y :
  fsubset X Y ->
  fsubset (names X) (names Y).
Proof. by move=> /eqP <-; rewrite namesfsU /fsubset fsetUA fsetUid. Qed.

Global Instance fset0_eqvar : {eqvar (@fset0 T')}.
Proof. move=> s; exact: imfset0. Qed.

Lemma namesfs0 : names fset0 = fset0.
Proof. by rewrite namesfsE big_nil. Qed.

Global Instance fset1_eqvar : {eqvar (@fset1 T')}.
Proof. move=> s x _ <-; exact: imfset1. Qed.

Global Instance fsetU_eqvar : {eqvar (@fsetU T')}.
Proof. move=> s X _ <- Y _ <-; exact: imfsetU. Qed.

Global Instance fsetI_eqvar : {eqvar (@fsetI T')}.
Proof. move=> s X _ <- Y _ <-; apply: imfsetI=> ????; exact: rename_inj. Qed.

Global Instance fsetD_eqvar : {eqvar (@fsetD T')}.
Proof.
move=> s X _ <- Y _ <-; apply/eq_fset=> x.
by rewrite !(mem_imfset_can _ _ (renameK s) (renameKV s), in_fsetD).
Qed.

Global Instance fdisjoint_eqvar : {eqvar (@fdisjoint T')}.
Proof.
by move=> ???????; rewrite /fdisjoint; finsupp.
Qed.

Global Instance fsubset_eqvar : {eqvar (@fsubset T')}.
Proof.
move=> s X _ <- Y _ <-.
apply/idP/idP; first exact: imfsetS.
rewrite -{2}(renameK s X) -{2}(renameK s Y); exact: imfsetS.
Qed.

Global Instance mem_fset_eqvar : {eqvar @mem _ (fset_predType T')}.
Proof.
move=> s X _ <- x _ <-; rewrite renamefsE mem_imfset_inj //.
exact: rename_inj.
Qed.

Lemma names_fset (xs : seq T') : names (fset xs) = names xs.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP.
  move=> n /namesfsP [x]; rewrite in_fset => x_xs n_x.
  by apply/namessP; eauto.
move=> n /namessP [x x_xs n_x].
by apply/namesfsP; exists x; rewrite ?in_fset.
Qed.

End SetNominalType.

Lemma namesfsnE (A : {fset name}) : names A = A.
Proof.
apply/eq_fset=> n; apply/namesfsP=> /=; have [inA|ninA] := boolP (n \in A).
  by exists n=> //; apply/namesnP.
by case=> [n' inA /namesnP nn']; move: ninA; rewrite nn' inA.
Qed.

Global Instance names_eqvar : {eqvar (@names T)}.
Proof. by move=> s x _ <-; rewrite names_rename. Qed.

Global Instance nomRJ (f : T -> S) (s : {fperm name}) :
  nomR s f (rename s \o f \o rename s^-1).
Proof. by move=> x _ <- /=; rewrite renameK. Qed.

Global Instance finsuppJ A (f1 f2 : T -> S) (s : {fperm name}) :
  {finsupp A f1} ->
  nomR s f1 f2 ->
  {finsupp (rename s A) f2} | 12.
Proof.
move=> fs_f1 f1f2 s' dis x _ <- /=; rewrite /nomR /= /nominalType_nominalRel.
have dis' : finsupp_perm A (s^-1 * s' * s).
  rewrite -{2}(fperm_invK s) /finsupp_perm suppJ.
  apply/eqP; rewrite -(imfsetK (fpermK s) A) -imfsetI; last first.
    by move=> ?? _ _; apply: fperm_inj.
  by move/eqP: dis=> ->; rewrite imfset0.
rewrite -{1}[x](renameKV s) -(f1f2 (rename s^-1 x) _ erefl).
rewrite -[LHS](renameKV s) 2![rename _ (rename _ (f1 _))]renameA.
rewrite fperm_mulA fs_f1 f1f2 !renameA 2!fperm_mulA fperm_mulsK.
by rewrite fperm_mulsV fperm_mul1s.
Qed.

Section SetTrivialNominalType.

Variable T' : trivialNominalType.

Let trivial_rename s (xs : {fset T'}) : rename s xs = xs.
Proof.
by rewrite -[RHS]imfset_id renamefsE; apply/eq_imfset=> x; rewrite renameT.
Qed.

Canonical fset_trivialNominalType :=
  Eval hnf in TrivialNominalType (FSet.fset_type T')
                                 (TrivialNominalMixin trivial_rename).
Canonical fset_of_trivialNominalType :=
  Eval hnf in [trivialNominalType of {fset T'}].

End SetTrivialNominalType.

Section FMapNominalType.

Implicit Type (m : {fmap T -> S}).

Definition fmap_rename s m :=
  mkfmapfp (fun x => rename s (m (rename s^-1 x)))
              (rename s @: domm m).

Definition fmap_names m :=
  names (domm m) :|: names (codomm m).

Lemma fmap_renameP : Nominal.axioms fmap_rename fmap_names.
Proof.
have names_dom s m: domm (fmap_rename s m) = rename s @: domm m.
  apply/eq_fset=> x; rewrite (mem_imfset_can _ _ (renameK _) (renameKV _)).
  apply/(sameP dommP)/(iffP dommP).
    move=> [y Py]; exists (rename s y); rewrite mkfmapfpE.
    by rewrite (mem_imfset_can _ _ (renameK _) (renameKV _)) mem_domm Py /=.
  case=> [y]; rewrite mkfmapfpE (mem_imfset_can _ _ (renameK _) (renameKV _)).
  rewrite mem_domm renameoE; case e: (m (rename s^-1 x))=> [y'|] //=.
  by move=> [e']; exists (rename s^-1 y); rewrite -e' renameK.
have names_codom s m:   codomm (fmap_rename s m) = rename s @: codomm m.
  apply/eq_fset=> y; rewrite (mem_imfset_can _ _ (renameK _) (renameKV _)).
  apply/(sameP codommP)/(iffP codommP).
    move=> [x Px]; exists (rename s x); rewrite mkfmapfpE.
    rewrite (mem_imfset_inj _ _ (@rename_inj _ _)) mem_domm Px /= renameK Px.
    by rewrite renameoE /= renameKV.
  case=> [x]; rewrite mkfmapfpE (mem_imfset_can _ _ (renameK _) (renameKV _)).
  rewrite mem_domm renameoE; case e: (m (rename s^-1 x))=> [x'|] //=.
  by move=> [e']; exists (rename s^-1 x); rewrite -e' renameK.
split.
- move=> s1 s2 m; apply/eq_fmap=> x; rewrite /fmap_rename.
  set m1 := mkfmapfp _ (rename s2 @: domm m).
  have domm_m1: domm m1 = rename s2 @: domm m.
    apply/eq_fset=> y; apply/(sameP idP)/(iffP idP).
      case/imfsetP=> [{} y Py ->]; apply/dommP.
      case/dommP: (Py)=> [v m_y].
      exists (rename s2 v); rewrite /m1 mkfmapfpE (mem_imfset (rename s2) Py).
      by rewrite renameK m_y.
    by move/dommP=> [v]; rewrite mkfmapfpE; case: ifP.
  rewrite domm_m1 -imfset_comp (eq_imfset (renameA _ _)).
  congr getm; apply/eq_mkfmapfp=> y; rewrite mkfmapfpE.
  rewrite (mem_imfset_can _ _ (renameK s2) (renameKV s2)) renameA.
  rewrite -fperm_inv_mul mem_domm; case e: (m (rename _ y)) => [z|] //=.
  by rewrite renameA.
- move=> n n' m; rewrite /fmap_names 2!in_fsetU 2!negb_or.
  case/andP=> [/namesfsPn hn1 /namesfsPn hn2].
  case/andP=> [/namesfsPn hn1' /namesfsPn hn2'].
  apply/eq_fmap=> x; rewrite mkfmapfpE.
  rewrite (mem_imfset_can _ _ (renameK _) (renameKV _)) fperm2V mem_domm.
  case e: (m x)=> [y|].
    have x_def: x \in domm m by rewrite mem_domm e.
    rewrite namesNNE; eauto; rewrite e /= renameoE /=.
    have y_def: y \in domm (invm m) by apply/codommP; eauto.
    by rewrite namesNNE; eauto.
  case e': (m _)=> [y|] //=.
  have x_def: rename (fperm2 n n') x \in domm m by rewrite mem_domm e'.
  rewrite -(renameK (fperm2 n n') x) fperm2V namesNNE in e; eauto.
  by rewrite e in e'.
- move=> n n' m Pn e.
  rewrite -{}e (_ : fmap_names _ = rename (fperm2 n n') (fmap_names m)).
    rewrite -{1}(fperm2L n n') -renamenE renamefsE.
    by rewrite (mem_imfset_inj _ _ (@rename_inj _ _)).
  rewrite /fmap_names renamefsE imfsetU names_dom names_rename.
  by rewrite names_codom names_rename.
Qed.

Definition fmap_nominalMixin := NominalMixin fmap_renameP.
Canonical fmap_nominalType :=
  Eval hnf in NominalType (FMap.fmap_type T S) fmap_nominalMixin.
Canonical fmap_of_nominalType :=
  Eval hnf in [nominalType of {fmap T -> S}].

Lemma namesmE m : names m = names (domm m) :|: names (codomm m).
Proof. by []. Qed.

Lemma renamemE s m k : rename s m k = rename s (m (rename s^-1 k)).
Proof.
rewrite {1}/rename /= /fmap_rename mkfmapfpE.
rewrite (mem_imfset_can _ _ (renameK s) (renameKV s)) mem_domm.
by case: (m (rename _ _)).
Qed.

Global Instance getm_eqvar : {eqvar @getm T S}.
Proof. by move=> s m _ <- k _ <-; rewrite renamemE renameK. Qed.

Lemma getm_nomR s m1 m2 : nomR s (getm m1) (getm m2) -> nomR s m1 m2.
Proof.
move=> m1m2; apply/eq_fmap=> k.
rewrite -[k](renameKV s); move: (rename s^-1 k) => {} k.
move/(_ k (rename s k) erefl): m1m2 => <-.
by symmetry; apply: getm_eqvar.
Qed.

Global Instance setm_eqvar : {eqvar (@setm T S)}.
Proof.
move=> ? ??? ??? ???.
by eapply getm_nomR=> ???; rewrite !setmE; finsupp.
Qed.

Global Instance remm_eqvar : {eqvar (@remm T S)}.
Proof.
move=> ? ??? ???.
by eapply getm_nomR=> ???; rewrite !remmE; finsupp.
Qed.

Global Instance filterm_eqvar : {eqvar (@filterm T S)}.
Proof.
move=> ? ??? ???.
by eapply getm_nomR=> ???; rewrite !filtermE; finsupp.
Qed.

Global Instance unionm_eqvar : {eqvar (@unionm T S)}.
Proof.
move=> ? ??? ???.
by eapply getm_nomR=> ???; rewrite !unionmE; finsupp.
Qed.

Lemma namesm_empty : names emptym = fset0.
Proof.
by rewrite namesmE domm0 codomm0 !namesfsE !big_nil fsetUid.
Qed.

Global Instance emptym_eqvar : {eqvar (@emptym T S)}.
Proof. by apply/names0P/eqP/namesm_empty. Qed.

Global Instance mkfmap_eqvar : {eqvar (@mkfmap T S)}.
Proof.
by move=> s kvs _ <-; elim: kvs=> [|[k v] kvs IH] /=; finsupp.
Qed.

Global Instance mkfmapf_eqvar : {eqvar (@mkfmapf T S)}.
Proof.
by move=> s f g fg ks1 ks2 ks12; rewrite /mkfmapf; finsupp.
Qed.

Global Instance mkfmapfp_eqvar : {eqvar (@mkfmapfp T S)}.
Proof.
by move=> ? ??? ???; rewrite /mkfmapfp; finsupp.
Qed.

Global Instance domm_eqvar : {eqvar (@domm T S)}.
Proof.
move=> s m _ <-.
apply/esym/eq_fset=> k; apply/(sameP idP)/(iffP idP).
  rewrite renamefsE=> /imfsetP [{} k Pk ->].
  move/dommP: Pk=> [v Pv]; apply/dommP; exists (rename s v).
  by rewrite renamemE renameK Pv.
move=> /dommP [v]; rewrite renamemE renamefsE=> Pv.
apply/imfsetP; exists (rename s^-1 k); last by rewrite renameKV.
apply/dommP; exists (rename s^-1 v).
by move: Pv; case: (m _)=> // v' [<-]; rewrite renameK.
Qed.

CoInductive fmap_names_spec n m : Prop :=
| PMFreeNamesKey k v of m k = Some v & n \in names k
| PMFreeNamesVal k v of m k = Some v & n \in names v.

Lemma namesmP n m :
  reflect (fmap_names_spec n m) (n \in names m).
Proof.
rewrite /names/=/fmap_names; apply/(iffP idP).
  case/fsetUP; rewrite !namesfsE big_tnth=> /bigcup_finP [i _].
    move: (mem_tnth i (in_tuple (domm m)))=> /dommP [v Pv].
    by apply: PMFreeNamesKey Pv.
  move: (mem_tnth i (in_tuple (domm (invm m))))=> /codommP [x m_x].
  by apply: PMFreeNamesVal m_x.
case=> [k v m_k n_in|k v m_k n_in]; apply/fsetUP.
  have /(tnthP (in_tuple (domm m))) [i i_in]: k \in domm m.
    by rewrite mem_domm m_k.
  left; rewrite namesfsE big_tnth; apply/bigcupP.
  by rewrite {}i_in in n_in; eexists; eauto.
have /(tnthP (in_tuple (domm (invm m)))) [i i_in]: v \in domm (invm m).
  by apply/codommP; eauto.
right; rewrite namesfsE big_tnth; apply/bigcupP.
by rewrite {}i_in in n_in; eexists; eauto.
Qed.

Lemma namesm_unionl m1 m2 : fsubset (names m1) (names (unionm m1 m2)).
Proof.
apply/fsubsetP=> n; case/namesmP=> [k v|k v] get_k Pn;
apply/namesmP; have get_k' : unionm m1 m2 k = Some v by rewrite unionmE get_k.
  by eapply PMFreeNamesKey; eauto.
by eapply PMFreeNamesVal; eauto.
Qed.

Lemma namesm_union_disjoint m1 m2 :
  fdisjoint (domm m1) (domm m2) ->
  names (unionm m1 m2) = names m1 :|: names m2.
Proof.
move=> /fdisjointP dis; apply/eqP; rewrite eqEfsubset.
apply/andP; split; first by eapply nom_finsuppP; finsupp.
apply/fsubsetP=> n /fsetUP []; case/namesmP=> [k v|k v] get_k Pn.
- apply/namesmP; eapply PMFreeNamesKey; eauto.
  by rewrite unionmE get_k.
- have {} get_k: unionm m1 m2 k = Some v by rewrite unionmE get_k.
  by apply/namesmP; eapply PMFreeNamesVal; eauto.
- case get_k': (m1 k) => [v'|] //=.
    have: k \in domm m1 by rewrite mem_domm get_k'.
    by move=> /dis; rewrite mem_domm get_k.
  have {} get_k: unionm m1 m2 k = Some v by rewrite unionmE get_k'.
  by apply/namesmP; eapply PMFreeNamesKey; eauto.
case get_k': (m1 k) => [v'|] //=.
  have: k \in domm m1 by rewrite mem_domm get_k'.
  by move=> /dis; rewrite mem_domm get_k.
have {} get_k: unionm m1 m2 k = Some v by rewrite unionmE get_k'.
by apply/namesmP; eapply PMFreeNamesVal; eauto.
Qed.

Lemma namesm_filter p m :
  fsubset (names (filterm p m)) (names m).
Proof.
apply/fsubsetP=> n; case/namesmP=> [k v|k v];
rewrite filtermE; case get_k: (m k)=> [v'|] //=;
case: p=> //= - [?] Pn; subst v'; apply/namesmP.
  by eapply PMFreeNamesKey; eauto.
by eapply PMFreeNamesVal; eauto.
Qed.

Lemma namesm_mkfmapf f ks :
  names (mkfmapf f ks) = names ks :|: names [seq f k | k <- ks].
Proof.
apply/eq_fset=> n; apply/namesmP/fsetUP.
  case=> [k v|k v]; rewrite mkfmapfE; case: ifP=> // in_ks [].
    by move=> _ {v} in_k; left; apply/namessP; eauto.
  move=> <- {v} in_fk; right; apply/namessP; exists (f k)=> //.
  by apply/mapP; eauto.
case=> [] /namessP => [[k in_ks in_k]|[v /mapP [k in_ks -> {v} in_fk]]].
  apply: (@PMFreeNamesKey n _ k (f k))=> //.
  by rewrite mkfmapfE in_ks.
apply: (@PMFreeNamesVal n _ k (f k))=> //.
by rewrite mkfmapfE in_ks.
Qed.

End FMapNominalType.

End Instances.

Section MoreFmap.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types T S R : nominalType.

Global Instance fmap_of_seq_eqvar T : {eqvar (@fmap_of_seq T)}.
Proof.
by move=> ????; eapply getm_nomR=> ???; rewrite !fmap_of_seqE; finsupp.
Qed.

Global Instance uncurrym_eqvar T S R : {eqvar (@uncurrym T S R)}.
Proof.
by move=> s ???; eapply getm_nomR=> ???; rewrite !uncurrymE; finsupp.
Qed.

Global Instance currym_eqvar T S R : {eqvar (@currym T S R)}.
Proof.
move=> s m _ <-.
apply/eq_fmap=> x.
move: (erefl (x \in domm (currym (rename s m)))).
rewrite {1}domm_curry -domm_eqvar.
rewrite (_ : (x \in @fst _ _ @: rename s (domm m)) =
             (rename s^-1 x \in @fst _ _ @: (domm m))).
  rewrite -domm_curry !mem_domm renamemE.
  case get_x: (currym m _)=> [n|];
  case get_x': (currym _ _)=> [n'|] //= _.
  congr Some; apply/eq_fmap=> y; rewrite renamemE.
  move: (currymE (rename s m) x y).
  rewrite get_x' /= renamemE pair_eqvar /= => <-.
  by rewrite currymE /= get_x /=.
rewrite -(mem_imfset_can _ _ (renameK s) (renameKV s)).
by rewrite !renamefsE -2!imfset_comp //.
Qed.

End MoreFmap.

Module SubNominal.

Section ClassDef.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Variable P : pred T.

Structure type := Pack {
  sort : subType P;
  _ : {eqvar P}
}.

Local Coercion sort : type >-> subType.

Implicit Type (s : {fperm name}).

Variable (sT : type).

Let subeqvar s x : P x = P (rename s x).
Proof. by case: sT => ? e; rewrite -[RHS]e. Qed.

Implicit Type (x : sT).

Definition subType_rename s x : sT :=
  Sub (rename s (val x))
      (eq_ind (P (val x)) is_true (valP x) _ (subeqvar s _)).

Definition subType_names x := names (val x).

Lemma subType_renameP : Nominal.axioms subType_rename subType_names.
Proof.
rewrite /subType_rename; split.
- by move=> s1 s2 s; apply: val_inj; rewrite /= !SubK renameA.
- move=> n n' x n_nin n'_nin; apply: val_inj; rewrite /= !SubK.
  by apply: namesNNE.
- move=> n n' x n_in /(f_equal val); rewrite /= !SubK.
  by apply: namesTeq.
Qed.

Definition nominalMixin := NominalMixin subType_renameP.
Definition nominalType := NominalType sT nominalMixin.

Definition pack (sT : subType P) m & phant sT := Pack sT m.

End ClassDef.

Module Import Exports.
Coercion sort : type >-> subType.
Coercion nominalType : type >-> Nominal.type.
Canonical nominalType.
Notation subNominalType := type.
Notation SubNominalType T m := (@pack _ _ _ m (Phant T)).
Notation "[ 'nominalMixin' 'of' T 'by' <: ]" :=
    (nominalMixin _ : Nominal.mixin_of T)
  (at level 0, format "[ 'nominalMixin'  'of'  T  'by'  <: ]") : form_scope.
End Exports.

End SubNominal.
Export SubNominal.Exports.

Section SubNominalTheory.

Variables (T : nominalType) (P : pred T) (sT : subNominalType P).

Implicit Types (s : {fperm name}) (x : sT).

Global Instance val_eqvar : {eqvar (@val _ _ sT)}.
Proof. move=> s x _ <-; symmetry; exact: SubK. Qed.

Lemma nomR_val s x1 x2 : nomR s (val x1) (val x2) -> nomR s x1 x2.
Proof. by move=> x1x2; apply: val_inj; rewrite -x1x2 val_eqvar. Qed.

Global Instance nomR_Sub s (y1 y2 : T) (p1 : P y1) (p2 : P y2) :
  nomR s y1 y2 -> nomR s (Sub y1 p1 : sT) (Sub y2 p2).
Proof. by move=> y1y2; eapply nomR_val; rewrite !SubK. Qed.

Lemma subnamesE x : names x = names (val x).
Proof. by []. Qed.

End SubNominalTheory.

Section TransferNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T : ordType) (S : nominalType) (f : T -> S) (g : S -> T).

Hypothesis fK : cancel f g.
Hypothesis gK : cancel g f.

Definition bij_rename s x := g (rename s (f x)).

Definition bij_names x := names (f x).

Lemma bij_renameP : Nominal.axioms bij_rename bij_names.
Proof.
rewrite /bij_rename /bij_names; split.
- by move=> ???; rewrite gK renameA.
- by move=> ?????; rewrite namesNNE.
- move=> ??? Pn h; apply: namesTeq; eauto.
  by apply: (canRL gK).
Qed.

Definition BijNominalMixin := NominalMixin bij_renameP.

End TransferNominalType.

Module BoundEq.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Section Def.

Variable T : nominalType.
Variable l : T -> {fset name}.
Hypothesis eq_l : {eqvar l}.

Implicit Types (x y : T) (s : {fperm name}).

Definition eq x y :=
  has (fun s => [&& fdisjoint (supp s) (names x :\: l x) &
                 rename s x == y])
      (enum_fperm (names x :|: names y)).

Lemma eqP x y :
  reflect (exists2 s : {fperm name}, fdisjoint (supp s) (names x :\: l x) &
                      rename s x = y)
          (eq x y).
Proof.
apply/(iffP idP); first by case/hasP=> s s_in /andP [dis /eqP e]; eauto.
case=> s dis e; rewrite /eq /=; apply/hasP.
have inj: {in names x &, injective s} by move=> ????; apply: fperm_inj.
exists (fperm s (names x)).
  by rewrite -enum_fpermE -e names_rename supp_fperm.
apply/andP; split.
  move: dis; rewrite 2![fdisjoint _ (_ :\: _)]fdisjointC.
  move=> /fdisjointP dis; apply/fdisjointP=> n n_in.
  move: (dis _ n_in); rewrite 2!mem_suppN=> /eqP {2}<-; apply/eqP.
  by apply/fpermE=> //; case/fsetDP: n_in.
by rewrite -e; apply/eqP/eq_in_rename=> n n_in; apply/fpermE=> //.
Qed.

Lemma eq_refl : reflexive eq.
Proof.
move=> x; apply/eqP; exists 1; first by rewrite supp1 /fdisjoint fset0I.
by rewrite rename1.
Qed.

Lemma eq_sym : symmetric eq.
Proof.
apply/symmetric_from_pre=> x y /eqP [s dis re].
apply/eqP; exists s^-1; last by rewrite -re renameK.
by rewrite supp_inv -{}re -eq_l -names_eqvar -fsetD_eqvar renameJ 1?namesfsnE.
Qed.

Lemma eq_trans : transitive eq.
Proof.
move=> z x y /eqP [s1 dis1 re1] /eqP [s2 dis2 re2].
apply/eqP.
exists (s2 * s1); last by rewrite -renameA re1.
move: {re2} dis2; rewrite -{}re1 -eq_l -names_eqvar -fsetD_eqvar.
rewrite renameJ 1?namesfsnE // => dis2.
by apply: (fdisjoint_trans (supp_mul _ _)); rewrite fdisjointUl dis2.
Qed.

Definition equivRel := Eval hnf in EquivRel eq eq_refl eq_sym eq_trans.

End Def.

End BoundEq.

Canonical BoundEq.equivRel.

Section Bound.

Local Open Scope quotient_scope.
Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Variable l : T -> {fset name}.
Hypothesis eq_l : {eqvar l}.

CoInductive bound_type := Bound of {eq_quot BoundEq.equivRel eq_l}.

Definition quot_of_bound b := let: Bound b := b in b.

Canonical bound_newType := [newType for quot_of_bound].
Definition bound_eqMixin := [eqMixin of bound_type by <:].
Canonical bound_eqType := Eval hnf in EqType bound_type bound_eqMixin.
Definition bound_choiceMixin := [choiceMixin of bound_type by <:].
Canonical bound_choiceType :=
  Eval hnf in ChoiceType bound_type bound_choiceMixin.
Definition bound_ordMixin := [ordMixin of bound_type by <:].
Canonical bound_ordType := Eval hnf in OrdType bound_type bound_ordMixin.

Implicit Types (D : {fset name}) (x y : T).
Implicit Types (xx : bound_type).

Lemma bind_key : unit. Proof. exact: tt. Qed.
Definition bind := locked_with bind_key (fun x => Bound (\pi x)).

Lemma unbind_key : unit. Proof. exact: tt. Qed.
Local Notation unbind_def :=
  (fun D xx =>
     let x := repr (val xx) in
     rename (avoid (D :\: (names x :\: l x)) (names x)) x).
Definition unbind := locked_with unbind_key unbind_def.

Lemma unbindK D : cancel (unbind D) bind.
Proof.
case=> xx; rewrite [bind]unlock [unbind]unlock /unbind_def /=; congr Bound.
symmetry; rewrite -[LHS]reprK /=; apply/eqmodP/BoundEq.eqP.
eexists; last by eauto.
move: (repr xx)=> {xx} x.
move: (supp_avoid (D :\: (names x :\: l x)) (names x)).
rewrite ![fdisjoint (supp _) _]fdisjointC; apply: fdisjoint_trans.
apply/fsubsetP=> n /fsetDP [n_in n_nin].
by rewrite !(in_fsetD, negb_and, negb_or, negbK) /= n_in n_nin.
Qed.

Lemma unbindP D xx : fdisjoint D (l (unbind D xx)).
Proof.
case: xx=> xx; rewrite [unbind]unlock /=.
move: (repr xx) => {xx} x.
set s := avoid (D :\: (names x :\: l x)) (names x); set x' := rename _ _.
rewrite -(fsetID D (names x :\: l x)) fdisjointUl; apply/andP; split.
  apply: (fdisjoint_trans (fsubsetIr _ _)).
  suff ->: names x :\: l x = names x' :\: l x'.
    rewrite fdisjointC; apply/fdisjointP=> n n_in.
    by rewrite in_fsetD negb_and negbK n_in.
  symmetry.
  rewrite /x' -eq_l -names_eqvar -[LHS]fsetD_eqvar renameJ // namesfsnE.
  move: (supp_avoid (D :\: (names x :\: l x)) (names x)).
  rewrite ![fdisjoint (supp _) _]fdisjointC; apply: fdisjoint_trans.
  apply/fsubsetP=> n /fsetDP [n_in n_nin].
  by rewrite !(in_fsetD, negb_and, negb_or, negbK) /= n_in n_nin.
rewrite fdisjointC /x' -[l x']namesfsnE.
apply: (@fdisjoint_trans _ _ (names x')).
  by move: x'=> x'; eapply nom_finsuppP; finsupp.
rewrite /x' names_rename /s; exact: avoidP.
Qed.

Lemma bind_eqP x y : (exists2 s : {fperm name},
                        fdisjoint (supp s) (names x :\: l x) &
                        rename s x = y) <->
                     bind x = bind y.
Proof.
rewrite [bind]unlock /=; split.
  by move=> /BoundEq.eqP e; congr Bound; apply/eqmodP.
by move=> [] /eqmodP/BoundEq.eqP.
Qed.

(* FIXME: Find better name for this *)
Lemma bind_eqPs x y : (exists s : {fperm name},
                          [/\ fdisjoint (supp s) (names x :\: l x),
                           fsubset (supp s) (l x :|: l y) &
                           rename s x = y]) <->
                      bind x = bind y.
Proof.
rewrite [bind]unlock /=; split.
  move=> [s [dis sub e]]; congr Bound; apply/eqmodP.
  by apply/BoundEq.eqP; eauto.
move=> [] /eqmodP/BoundEq.eqP [s dis <- {y}].
(* FIXME: This might be useful somewhere else *)
have sub : fsubset (supp (fperm s (names x))) (supp s).
  apply/fsubsetP=> /= n n_in.
  case/fsubsetP/(_ _ n_in)/fsetUP: (supp_fperm s (names x))=> [n_in_x|].
    by move: n_in; rewrite !mem_supp fpermE // => ????; apply: fperm_inj.
  case/imfsetP => n' n'_in e_n'; move: n_in; rewrite e_n'.
  rewrite fperm_supp (_ : s n' = fperm s (names x) n').
    rewrite fperm_supp mem_supp fpermE ?mem_supp // => ????.
    exact: fperm_inj.
  by rewrite fpermE // => ????; apply: fperm_inj.
exists (fperm s (names x)); split; last by rewrite -renameP.
  by apply: fdisjoint_trans; eauto.
apply/fsubsetP=> n n_in.
case/fsubsetP/(_ _ n_in)/fsetUP: (supp_fperm s (names x)) => n_in_x.
  move/fsubsetP/(_ _ n_in) in sub; move/fdisjointP/(_ _ sub): dis.
  by rewrite in_fsetD negb_and negbK n_in_x orbF in_fsetU => ->.
case/imfsetP: n_in_x n_in => {} n n_in -> sn_in.
move/fsubsetP/(_ _ sn_in): sub; rewrite fperm_supp => n_in_s.
apply/fsetUP; right; rewrite -eq_l -renamenE -mem_fset_eqvar renameT.
move/fdisjointP/(_ _ n_in_s): dis.
by rewrite in_fsetD negb_and negbK n_in orbF.
Qed.

CoInductive ubind_spec D x : T -> Prop :=
| UBindSpec (s : {fperm name}) of fdisjoint (supp s) (names x :\: l x)
  & fdisjoint (supp s) D : ubind_spec D x (rename s x).

Lemma ubindP D x : fdisjoint D (l x) -> ubind_spec D x (unbind D (bind x)).
Proof.
case/esym/bind_eqP: (unbindK D (bind x)) (unbindP D (bind x))=> s dis <- disx.
pose s' := fperm s (l x).
have dis': fdisjoint (supp s') (names x :\: l x).
  apply: (fdisjoint_trans (supp_fperm s (l x))).
  rewrite fdisjointC; apply/fdisjointP=> n /fsetDP [] n_in n_nin.
  rewrite in_fsetU negb_or n_nin /=.
  have e : s n = n.
    apply/suppPn; move: dis; rewrite fdisjointC; move/fdisjointP; apply.
    by apply/fsetDP; split.
  rewrite -e mem_imfset_inj //; exact: fperm_inj.
have e: rename s x = rename s' x.
  apply/eq_in_rename=> n n_in; symmetry; rewrite /s'.
  have [n_in'|n_nin] := boolP (n \in l x).
    rewrite fpermE // => ????; exact: fperm_inj.
  by transitivity n; last symmetry; apply/suppPn; [move: dis'|move: dis];
  rewrite fdisjointC; move/fdisjointP; apply; apply/fsetDP; split.
move=> dis''; rewrite e; apply: UBindSpec=> //.
apply: (fdisjoint_trans (supp_fperm _ _)).
by rewrite fdisjointUl fdisjointC dis'' /= -renamefsE eq_l fdisjointC.
Qed.

Lemma ubindP0 x : ubind_spec fset0 x (unbind fset0 (bind x)).
Proof. exact: ubindP (fdisjoint0s _). Qed.

Definition bound_rename s xx := bind (rename s (unbind fset0 xx)).

Let bound_rename_morph s x : bound_rename s (bind x) = bind (rename s x).
Proof.
rewrite /bound_rename; case: ubindP0=> s' dis _; apply/esym/bind_eqP.
exists (s * s' * s^-1); last by rewrite -renameA renameK renameA.
by rewrite suppJ -renamefsE -eq_l -names_eqvar -fsetD_eqvar -fdisjoint_eqvar.
Qed.

Definition bound_names xx :=
  let x := unbind fset0 xx in
  names x :\: l x.

Let bound_names_morph x : bound_names (bind x) = names x :\: l x.
Proof.
rewrite /bound_names; case: ubindP0=> s' dis _.
by rewrite -eq_l -names_eqvar -fsetD_eqvar renameJ // namesfsnE.
Qed.

Lemma bound_renameP : Nominal.axioms bound_rename bound_names.
Proof.
split.
- move=> s1 s2 xx; rewrite -[xx](unbindK fset0).
  rewrite bound_rename_morph //= bound_rename_morph //= ?renameA.
  by rewrite bound_rename_morph.
- move=> n n' xx.
  rewrite -[xx](unbindK fset0) bound_names_morph; move: (unbind _ _)=> {xx} x.
  rewrite bound_rename_morph=> n_nin n'_nin; apply/esym/bind_eqP; eexists=> //.
  apply: (fdisjoint_trans (fsubset_supp_fperm2 n n')).
  by rewrite fdisjointC !fdisjointUr !fdisjoints1 n'_nin n_nin fdisjoints0.
- move=> /= n n' xx.
  rewrite -[xx](unbindK fset0) bound_names_morph; set s := fperm2 n n'.
  move/(mem_imfset s).
  rewrite -[s @: _]renamefsE fsetD_eqvar renamefsE -names_rename.
  move: {xx} (unbind _ _)=> x; rewrite bound_rename_morph {1}/s fperm2L eq_l.
  by move=> n'_in e; rewrite -bound_names_morph -e bound_names_morph.
Qed.

Definition bound_nominalMixin := NominalMixin bound_renameP.
Canonical bound_nominalType :=
  Eval hnf in NominalType bound_type bound_nominalMixin.

Global Instance bind_eqvar : {eqvar bind}.
Proof. move=> ? ? _ <-; exact: bound_rename_morph. Qed.

Lemma namesbE x : names (bind x) = names x :\: l x.
Proof. exact: bound_names_morph. Qed.

Section Elim.

Variable S : nominalType.

Definition elimb D (f : T -> S) xx :=
  f (unbind D xx).

Lemma elimbE0 D f x :
  l x = fset0 ->
  elimb D f (bind x) = f x.
Proof.
move=> lx_0; rewrite /elimb.
move: (fdisjoints0 D); rewrite -lx_0 => dis.
case: (ubindP dis)=> s; rewrite lx_0 fsetD0 => dis'.
by rewrite renameJ.
Qed.

Lemma elimbE D f x :
  {finsupp D f} ->
  fdisjoint D (l x) ->
  fdisjoint (names (f x)) (l x) ->
  elimb D f (bind x) = f x.
Proof.
move=> fs_f dis dis'; rewrite /elimb.
case: (ubindP dis) => /= s dis'' dis'''.
rewrite -(fs_f s dis''') renameJ // fdisjointC.
suffices ?: fsubset (names (f x)) (D :|: names x :\: l x).
  apply: fdisjoint_trans; first by eauto.
  by rewrite fdisjointUl fdisjointC dis''' fdisjointC.
rewrite -(fsetDidPl dis') -(fsetDidPl dis) -fsetDUl fsetSD //.
by eapply nom_finsuppP; finsupp.
Qed.

End Elim.

End Bound.

Notation "{ 'bound' l }" := (@bound_type _ l _)
  (at level 0, format "{ 'bound'  l }") : type_scope.

Arguments ubindP {_ _ _ _ _} _.
Arguments bind {_ _ _} _.

Section Bound2.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : nominalType).
Variables (lT : T -> {fset name}) (lS : S -> {fset name}).
Hypothesis (eq_T : {eqvar lT}) (eq_S : {eqvar lS}).

Implicit Types (x : T) (y : S) (xx : {bound lT}) (yy : {bound lS}).
Implicit Types (s : {fperm name}).

Definition unbind2 D xx yy :=
  let x := unbind (D :|: names yy) xx in
  let y := unbind (D :|: names x) yy in
  (x, y).

CoInductive ubind2_spec D x y : T * S -> Prop :=
| UBind2Spec s of fdisjoint (supp s) (names x :\: lT x)
  & fdisjoint (supp s) (names y :\: lS y)
  & fdisjoint (supp s) D
  : ubind2_spec D x y (rename s x, rename s y).

Lemma ubind2P D x y :
  fdisjoint D (lT x :|: lS y) ->
  fdisjoint (lT x) (names y) ->
  fdisjoint (lS y) (names x) ->
  ubind2_spec D x y (unbind2 D (bind x) (bind y)).
Proof.
rewrite fdisjointUr /unbind2=> /andP [dis_x dis_y] disxy disyx.
set xx := bind x; set yy := bind y.
have dis: fdisjoint (D :|: names yy) (lT x).
  rewrite /yy fdisjointUl dis_x /=.
  move: disxy; rewrite fdisjointC; apply: fdisjoint_trans.
  by eapply nom_finsuppP; finsupp.
case: (ubindP dis)=> s1 dis_s1; rewrite fdisjointUr.
case/andP => dis_s1D dis_s1_yy.
rewrite -(renameJ dis_s1_yy) /yy bind_eqvar.
have dis': fdisjoint (D :|: names (rename s1 x)) (lS (rename s1 y)).
  rewrite -(@renameJ _ s1 D) ?namesfsnE // -names_eqvar -fsetU_eqvar -eq_S.
  by rewrite -fdisjoint_eqvar fdisjointUl dis_y fdisjointC.
case: (ubindP dis') => /= s2 dis_s2; rewrite fdisjointUr.
case/andP=> dis_s2D dis_s2_x.
rewrite -(renameJ dis_s2_x) !renameA.
apply: UBind2Spec.
- apply: (fdisjoint_trans (supp_mul _ _)).
  rewrite fdisjointUl dis_s1 andbT; rewrite -[_ :\: _]namesfsnE in dis_s1.
  rewrite -(renameJ dis_s1) fsetD_eqvar names_eqvar eq_T.
  rewrite fdisjointC; move: dis_s2_x; rewrite fdisjointC.
  by apply: fdisjoint_trans; rewrite fsubDset fsubsetUr.
- apply: (fdisjoint_trans (supp_mul s2 s1)); rewrite fdisjointUl.
  rewrite /yy namesbE in dis_s1_yy; rewrite dis_s1_yy.
  rewrite -eq_S -names_eqvar -fsetD_eqvar renameJ ?namesfsnE // in dis_s2.
  by rewrite dis_s2.
by apply: (fdisjoint_trans (supp_mul s2 s1)); rewrite fdisjointUl dis_s2D.
Qed.

Lemma ubind2P0 x y :
  fdisjoint (lT x) (names y) ->
  fdisjoint (lS y) (names x) ->
  ubind2_spec fset0 x y (unbind2 fset0 (bind x) (bind y)).
Proof. exact: ubind2P (fdisjoint0s _). Qed.

End Bound2.

Section TrivialNominalType.

Variable T : trivialNominalType.
Variable l : T -> {fset name}.
Hypothesis eq_l : {eqvar l}.

Let bound_renameT s (xx : {bound l}) : rename s xx = xx.
Proof.
by rewrite -(unbindK fset0 xx) bind_eqvar renameJ // namesT fdisjoints0.
Qed.

Canonical bound_trivialNominalType :=
  Eval hnf in TrivialNominalType (bound_type eq_l)
                                 (TrivialNominalMixin bound_renameT).

End TrivialNominalType.

Module Restriction.

Section ClassDef.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Record law (T : nominalType) (hide : {fset name} -> T -> T) := Law {
  _ : {eqvar hide};
  _ : forall A x, hide A x = hide (A :&: names x) x;
  _ : forall A1 A2 x, hide A1 (hide A2 x) = hide (A1 :|: A2) x;
  _ : forall x, hide fset0 x = x;
  _ : forall A x, fdisjoint A (names (hide A x))
}.

Record mixin_of (T : nominalType) := Mixin {
  hide : {fset name} -> T -> T;
  _ : law hide
}.

Record class_of T :=
  Class {base : Nominal.class_of T; mixin : mixin_of (Nominal.Pack base)}.
Local Coercion base : class_of >-> Nominal.class_of.

Structure type := Pack {sort; _ : class_of sort}.
Local Coercion sort : type >-> Sortclass.
Variables (T : Type) (cT : type).
Definition class := let: Pack _ c as cT' := cT return class_of cT' in c.
Definition clone c of phant_id class c := @Pack T c.
Let xT := let: Pack T _ := cT in T.
Notation xclass := (class : class_of xT).

Definition pack b0 (m0 : mixin_of (@Nominal.Pack T b0)) :=
  fun bT b & phant_id (Nominal.class bT) b =>
  fun    m & phant_id m0 m => Pack (@Class T b m).

(* Inheritance *)
Definition eqType := @Equality.Pack cT xclass.
Definition choiceType := @Choice.Pack cT xclass.
Definition ordType := @Ord.Pack cT xclass.
Definition nominalType := @Nominal.Pack cT xclass.

End ClassDef.

Module Import Exports.
Coercion base : class_of >-> Nominal.class_of.
Coercion mixin : class_of >-> mixin_of.
Coercion sort : type >-> Sortclass.
Coercion eqType : type >-> Equality.type.
Canonical eqType.
Coercion choiceType : type >-> Choice.type.
Canonical choiceType.
Coercion ordType : type >-> Ord.type.
Canonical ordType.
Coercion nominalType : type >-> Nominal.type.
Canonical nominalType.
Notation restrType := type.
Notation restrMixin := mixin_of.
Notation RestrMixin := Mixin.
Notation RestrType T m := (@pack T _ m _ _ id _ id).
Notation "[ 'restrType' 'of' T 'for' cT ]" :=  (@clone T cT _ idfun)
  (at level 0, format "[ 'restrType'  'of'  T  'for'  cT ]") : form_scope.
Notation "[ 'restrType' 'of' T ]" := (@clone T _ _ id)
  (at level 0, format "[ 'restrType'  'of'  T ]") : form_scope.
End Exports.

End Restriction.
Export Restriction.Exports.

Section RestrictionTheory.

Variable T : restrType.

Local Open Scope fset_scope.

Implicit Types (A : {fset name}) (x : T).

Definition hide A x : T :=
  Restriction.hide (Restriction.class T) A x.

Global Instance hide_eqvar : {eqvar hide}.
Proof. by rewrite /hide; case: T=> [? [? [? []]] ?]. Qed.

Lemma hideI A x : hide A x = hide (A :&: names x) x.
Proof. by rewrite /hide; move: A x; case: T=> [? [? [? []]] ?]. Qed.

Lemma hideU A1 A2 x : hide A1 (hide A2 x) = hide (A1 :|: A2) x.
Proof. by rewrite /hide; move: A1 A2 x; case: T=> [? [? [? []]] ?]. Qed.

Lemma hide0 x : hide fset0 x = x.
Proof. by rewrite /hide; move: x; case: T=> [? [? [? []]] ?]. Qed.

Lemma hideP A x : fdisjoint A (names (hide A x)).
Proof. by rewrite /hide; move: A x; case: T => [? [? [? []]] ?]. Qed.

Lemma hideD A x : fdisjoint A (names x) -> hide A x = x.
Proof. by rewrite hideI=> /eqP ->; rewrite hide0. Qed.

Lemma names_hide A x : fsubset (names (hide A x)) (names x :\: A).
Proof.
apply/fsubsetP=> n n_in.
have n_nin: n \notin A by move: n_in; apply/contraTN/fdisjointP/hideP.
have/fsubsetP/(_ _ n_in): fsubset (names (hide A x)) (names A :|: names x).
  by apply nom_finsuppP; finsupp.
by rewrite in_fsetU in_fsetD namesfsnE (negbTE n_nin).
Qed.

End RestrictionTheory.

Section OptionRestriction.

Variable T : restrType.

Definition option_hide A := @omap T _ (hide A).

Lemma option_hide_law : Restriction.law option_hide.
Proof.
rewrite /option_hide; constructor=> /=.
- finsupp.
- by move=> A [x|] //=; rewrite hideI.
- by move=> A1 A2 [x|] //=; rewrite hideU.
- by move=> [x|] //=; rewrite hide0.
- by move=> A [x|] //=; rewrite ?hideP ?fdisjoints0.
Qed.

Definition option_restrMixin := RestrMixin option_hide_law.
Canonical option_restrType :=
  Eval hnf in RestrType (option T) option_restrMixin.

End OptionRestriction.

Module Type FreeRestrictionSig.

Implicit Types (A : {fset name}) (T S : nominalType) (s : {fperm name}).

Local Open Scope fset_scope.

Parameter restr_of : forall T, phant T -> restrType.

Notation "{ 'restr' T }" := (@restr_of _ (Phant T))
  (at level 0, format "{ 'restr'  T }") : type_scope.

Parameter Restr : forall T, T -> {restr T}.

Parameter Restr_eqvar : forall T, {eqvar (@Restr T)}.

Parameter namesrE : forall T (x : T), names (Restr x) = names x.

Parameter names_hider :
  forall T A (xx : {restr T}), names (hide A xx) = names xx :\: A.

Parameter restr_eqP :
  forall T A1 (x1 : T) A2 (x2 : T),
  (exists2 s : {fperm name},
     fdisjoint (supp s) (names x1 :\: A1) &
     (rename s (A1 :&: names x1), rename s x1) =
     (A2 :&: names x2, x2))
  <-> hide A1 (Restr x1) = hide A2 (Restr x2).

Parameter restr_eqPs :
  forall T A1 (x1 : T) A2 (x2 : T),
  (exists s : {fperm name},
     [/\ fdisjoint (supp s) (names x1 :\: A1),
         fsubset (supp s) (A1 :|: A2) &
         (rename s (A1 :&: names x1), rename s x1) =
         (A2 :&: names x2, x2)])
  <-> hide A1 (Restr x1) = hide A2 (Restr x2).

CoInductive restr_spec T A : {restr T} -> Prop :=
| RestrSpec A' x of fdisjoint A A' & fsubset A' (names x)
  : restr_spec A (hide A' (Restr x)).

Parameter restrP : forall T A (xx : {restr T}), restr_spec A xx.

Parameter elimr :
  forall (T S : nominalType),
    {fset name} -> ({fset name} -> T -> S) -> {restr T} -> S.

Parameter elimrE0 :
  forall (T S : nominalType) A (f : {fset name} -> T -> S) x,
    elimr A f (Restr x) = f fset0 x.

Parameter elimrE :
  forall (T S : nominalType) A (f : {fset name} -> T -> S) A' x,
    {finsupp A f} ->
    fdisjoint A A' ->
    fdisjoint (names (f A' x)) A' ->
    fsubset A' (names x) ->
    elimr A f (hide A' (Restr x)) = f A' x.

End FreeRestrictionSig.

Module Export FreeRestriction : FreeRestrictionSig.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Section Def.

Variable T : nominalType.

Implicit Types (A : {fset name}) (x : T).

Record prerestr := PreRestr_ {
  prval :> {fset name} * T;
  _ : fsubset prval.1 (names prval.2)
}.

Lemma prerestr_eqvar :
  {eqvar (fun p : {fset name} * T => fsubset p.1 (names p.2))}.
Proof. by move=> /= s p1 p2 p1p2; finsupp. Qed.

Canonical prerestr_subType := Eval hnf in [subType for prval].
Definition prerestr_eqMixin := [eqMixin of prerestr by <:].
Canonical prerestr_eqType := Eval hnf in EqType prerestr prerestr_eqMixin.
Definition prerestr_choiceMixin := [choiceMixin of prerestr by <:].
Canonical prerestr_choiceType :=
  Eval hnf in ChoiceType prerestr prerestr_choiceMixin.
Definition prerestr_ordMixin := [ordMixin of prerestr by <:].
Canonical prerestr_ordType := Eval hnf in OrdType prerestr prerestr_ordMixin.
Canonical prerestr_subNominalType :=
  Eval hnf in SubNominalType prerestr prerestr_eqvar.
Definition prerestr_nominalMixin := [nominalMixin of prerestr by <:].
Canonical prerestr_nominalType :=
  Eval hnf in NominalType prerestr prerestr_nominalMixin.

Definition PreRestr A x :=
  nosimpl (@PreRestr_ (A :&: names x, x) (fsubsetIr _ _)).

Global Instance PreRestr_eqvar : {eqvar PreRestr}.
Proof. by move=> s A _ <- x _ <-; finsupp. Qed.

Definition prerestr_op (p : prerestr) := (val p).1.

Global Instance prerestr_op_eqvar : {eqvar prerestr_op}.
Proof. by move=> s p1 p2 p1p2; rewrite /prerestr_op; finsupp. Qed.

Definition restr_type := {bound prerestr_op}.

Canonical restr_eqType := [eqType of restr_type].
Canonical restr_choiceType := [choiceType of restr_type].
Canonical restr_ordType := [ordType of restr_type].
Canonical restr_nominalType := [nominalType of restr_type].

Implicit Types (s : {fperm name}) (xx : restr_type).

Definition restr A x : restr_type :=
  bind (PreRestr A x).

Lemma restrI A x : restr A x = restr (A :&: names x) x.
Proof.
rewrite /restr; congr bind; apply: val_inj=> /=.
by rewrite -fsetIA fsetIid.
Qed.

Lemma restr_eqP_int A1 x1 A2 x2 :
  (exists2 s : {fperm name},
     fdisjoint (supp s) (names x1 :\: A1) &
     (rename s (A1 :&: names x1), rename s x1) =
     (A2 :&: names x2, x2))
  <-> restr A1 x1 = restr A2 x2.
Proof.
rewrite /restr -bind_eqP /= /prerestr_op /=; split.
  case=> s dis [e1 e2]; exists s.
    rewrite subnamesE /= fsetDUl /= namesfsnE fsetDv fset0U.
    by rewrite fsetDIr fsetDv fsetU0.
  by apply/val_inj=> /=; rewrite pair_eqvar /= e1 e2.
rewrite !subnamesE /= namespE /= fsetDUl /= namesfsnE fsetDv fset0U.
rewrite fsetDIr fsetDv fsetU0=> - [s dis /(congr1 val) /= <-].
by exists s.
Qed.

Lemma restr_eqPs_int A1 x1 A2 x2 :
  (exists s, [/\ fdisjoint (supp s) (names x1 :\: A1),
                 fsubset (supp s) (A1 :|: A2) &
                 (rename s (A1 :&: names x1), rename s x1) =
                 (A2 :&: names x2, x2)])
  <-> restr A1 x1 = restr A2 x2.
Proof.
rewrite /restr /= /prerestr_op /=; split.
  rewrite -bind_eqP.
  case=> s [dis sub [e1 e2]]; exists s.
    rewrite subnamesE /= fsetDUl /= namesfsnE fsetDv fset0U.
    by rewrite fsetDIr fsetDv fsetU0.
  by apply/val_inj=> /=; rewrite pair_eqvar /= e1 e2.
rewrite -bind_eqPs !subnamesE /= namespE /= fsetDUl /= namesfsnE fsetDv fset0U.
rewrite fsetDIr fsetDv fsetU0=> - [s [dis sub /(congr1 val) /= <-]].
exists s; split=> //; apply: fsubset_trans; first exact: sub.
by rewrite fsetUSS // fsubsetIl.
Qed.

CoInductive urestr_spec D A x : {fset name} * T -> Prop :=
| URestrSpec s of fdisjoint D (rename s A)
  & fdisjoint (supp s) (names x :\: A)
  & fdisjoint (supp s) D
  : urestr_spec D A x (rename s A, rename s x).

Lemma urestrP D A x :
  fdisjoint D A ->
  fsubset A (names x) ->
  urestr_spec D A x (val (unbind D (restr A x))).
Proof.
move=> dis /fsetIidPl e; move: (unbindP D (restr A x)); rewrite /restr /=.
case: ubindP; first by rewrite /= /prerestr_op /= e.
move=> //= s; rewrite subnamesE /prerestr_op pair_eqvar /= e.
rewrite {1}/names /= fsetDUl /= namesfsnE fsetDv fset0U.
move=> dis_s sub disD; exact: URestrSpec.
Qed.

Lemma urestrP0 A x :
  fsubset A (names x) ->
  urestr_spec fset0 A x (val (unbind fset0 (restr A x))).
Proof. exact: urestrP (fdisjoint0s _). Qed.

CoInductive restr_spec_int D : restr_type -> Prop :=
| RestrSpecInt A x of fdisjoint D A & fsubset A (names x)
  : restr_spec_int D (restr A x).

Lemma restrP_int D xx : restr_spec_int D xx.
Proof.
rewrite -[xx](unbindK D).
case: (unbind _ _) (unbindP D xx) => {xx} - [A x] /= sub dis.
rewrite (_ : bind _ = restr A x); first exact: RestrSpecInt.
rewrite /restr; congr bind; apply: val_inj=> /=; congr pair.
by apply/esym/fsetIidPl.
Qed.

Lemma namesrE_int A x : names (restr A x) = names x :\: A.
Proof.
rewrite -[RHS]fset0U -(fsetDv (names x)) -fsetDIr fsetIC restrI.
move: (A :&: names x) (fsubsetIr A (names x))=> {} A subA.
rewrite /restr namesbE /= /prerestr_op /= subnamesE fsetDUl /=.
by rewrite namesfsnE fsetDv fset0U fsetIC fsetDIr fsetDv fset0U.
Qed.

Instance restr_eqvar : {eqvar restr}.
Proof. by move=> s A _ <- x _ <-; rewrite /restr; finsupp. Qed.

Definition restr_hide A xx :=
  let: (A', x) := val (unbind fset0 xx) in
  restr (A :|: A') x.

Lemma restr_hideE A A' x : restr_hide A (restr A' x) = restr (A :|: A') x.
Proof.
rewrite /restr_hide (restrI A') (restrI (_ :|: _)) fsetIUl.
move: (A' :&: names x) (fsubsetIr A' (names x)) => {} A' subA'.
case: (urestrP0 subA')=> s _ dis sub.
rewrite -{1}(renameKV s A) -fsetU_eqvar -restr_eqvar renameJ; last first.
  rewrite namesrE_int fsetUC fdisjointC; rewrite fdisjointC in dis.
  by apply: fdisjoint_trans dis; rewrite -fsetDDl fsubDset fsubsetUr.
rewrite [LHS]restrI fsetIUl (fsetIidPl subA') -(fsetID (names x) A').
rewrite ![_ :|: _ :\: _]fsetUC !fsetIUr -!fsetUA !fsetIA.
rewrite !(fsetUidPr (fsubsetIr _ A')) -[_ :&: _](renameK s) fsetI_eqvar.
rewrite renameKV [rename s _]renameJ ?namesfsnE // renameJ //.
rewrite supp_inv fdisjointC namesfsnE; rewrite fdisjointC in dis.
apply: fdisjoint_trans dis; exact: fsubsetIr.
Qed.

Lemma restr_hide_law : Restriction.law restr_hide.
Proof.
constructor.
- move=> s A _ <- xx _ <-; case/(restrP_int fset0): xx=> A' x _ sub.
  by rewrite !(restr_eqvar, restr_hideE); finsupp.
- move=> A; case/(restrP_int fset0)=> A' x _ sub; rewrite !restr_hideE.
  rewrite namesrE_int [LHS]restrI fsetIUl (fsetIidPl sub); congr restr.
  rewrite -{1}(fsetID (names x) A') [in A :&: _]fsetUC fsetIUr -fsetUA.
  by rewrite fsetIA (fsetUidPr (fsubsetIr _ _)).
- move=> A1 A2; case/(restrP_int fset0)=> A'' x _ _.
  by rewrite !restr_hideE fsetUA.
- by case/(restrP_int fset0)=> A x _ sub; rewrite restr_hideE fset0U.
move=> A; case/(restrP_int fset0)=> A' x _ sub.
rewrite restr_hideE namesrE_int fdisjointC; apply/fsetDidPl.
by rewrite fsetDDl -fsetUA [A' :|: _]fsetUC fsetUA fsetUid.
Qed.

Definition restr_restrMixin := RestrMixin restr_hide_law.
Definition restr_of of phant T := RestrType restr_type restr_restrMixin.
Notation "{ 'restr' T }" := (restr_of (Phant T))
  (at level 0, format "{ 'restr'  T }") : type_scope.

Definition Restr x : {restr T} := restr fset0 x.

Lemma Restr_eqvar : {eqvar Restr}.
Proof. by rewrite /Restr; finsupp. Qed.

Lemma namesrE x : names (Restr x) = names x.
Proof. by rewrite /Restr namesrE_int fsetD0. Qed.

Lemma names_hider A (xx : {restr T}) : names (hide A xx) = names xx :\: A.
Proof.
case/(restrP_int fset0): xx=> A' x _ sub.
by rewrite /hide /= restr_hideE !namesrE_int fsetDDl fsetUC.
Qed.

Lemma restr_eqP A1 x1 A2 x2 :
  (exists2 s : {fperm name},
     fdisjoint (supp s) (names x1 :\: A1) &
     (rename s (A1 :&: names x1), rename s x1) =
     (A2 :&: names x2, x2))
  <-> hide A1 (Restr x1) = hide A2 (Restr x2).
Proof.
by rewrite restr_eqP_int /Restr /hide /= !restr_hideE !fsetU0.
Qed.

Lemma restr_eqPs A1 x1 A2 x2 :
  (exists s, [/\ fdisjoint (supp s) (names x1 :\: A1),
                 fsubset (supp s) (A1 :|: A2) &
                 (rename s (A1 :&: names x1), rename s x1) =
                 (A2 :&: names x2, x2)])
  <-> hide A1 (Restr x1) = hide A2 (Restr x2).
Proof.
by rewrite restr_eqPs_int /Restr /hide /= !restr_hideE !fsetU0.
Qed.

CoInductive restr_spec A : {restr T} -> Prop :=
| RestrSpec A' x of fdisjoint A A' & fsubset A' (names x)
  : restr_spec A (hide A' (Restr x)).

Lemma restrP A (xx : {restr T}) : restr_spec A xx.
Proof.
case/(restrP_int A): xx=> A' x dis sub.
rewrite -[A']fsetU0 -restr_hideE; exact: RestrSpec.
Qed.

Definition elimr (S : nominalType) A (f : {fset name} -> T -> S)
  (xx : {restr T}) :=
  elimb A (fun p => f (val p).1 (val p).2) xx.

Lemma elimrE0 (S : nominalType) A (f : {fset name} -> T -> S) x :
  elimr A f (Restr x) = f fset0 x.
Proof.
by rewrite /elimr /Restr /restr elimbE0 /prerestr_op /= fset0I.
Qed.

Lemma elimrE (S : nominalType) A (f : {fset name} -> T -> S) A' x :
  {finsupp A f} ->
  fdisjoint A A' ->
  fdisjoint (names (f A' x)) A' ->
  fsubset A' (names x) ->
  elimr A f (hide A' (Restr x)) = f A' x.
Proof.
move=> fs_f dis1 dis2 sub.
rewrite /elimr /restr /Restr /hide /= restr_hideE fsetU0.
by rewrite elimbE /prerestr_op /= ?(fsetIidPl sub).
Qed.

End Def.

End FreeRestriction.

Notation "{ 'restr' T }" := (restr_of (Phant T))
  (at level 0, format "{ 'restr'  T }") : type_scope.

Existing Instance Restr_eqvar.

Section FreeRestrictionTheory.

Local Open Scope fset_scope.

Variable (T : nominalType).

Implicit Types (x : T).

Lemma restr_eq0 A x1 x2 :
  Restr x1 = hide A (Restr x2) -> x1 = x2 /\ fdisjoint A (names x1).
Proof.
rewrite -[LHS]hide0; case/restr_eqP=> s.
rewrite fsetD0 fset0I renameJ ?namesfs0 ?fdisjoints0 // => dis.
by rewrite renameJ // /fdisjoint => - [-> ->]; split.
Qed.

Lemma Restr_inj : injective (@Restr T).
Proof. by move=> x1 x2; rewrite -[RHS]hide0=> /restr_eq0 [? _]. Qed.

End FreeRestrictionTheory.

Section TrivialFreeRestriction.

Variable (T : trivialNominalType).

Implicit Types (s : {fperm name}) (A : {fset name}) (x : T) (xx : {restr T}).

Lemma restr_renameT s xx : rename s xx = xx.
Proof.
case/(restrP fset0): xx => A x _.
rewrite namesT fsubset0 => /eqP ->.
by rewrite hide0 Restr_eqvar renameT.
Qed.

Definition restr_trivialNominalMixin :=
  TrivialNominalMixin restr_renameT.
Canonical restr_trivialNominalType :=
  Eval hnf in TrivialNominalType {restr T} restr_trivialNominalMixin.

(* FIXME: This should be generalizable to any trivial nominal type with a
   restriction structure *)
Lemma hideT A (xx : {restr T}) : hide A xx = xx.
Proof. by rewrite hideI namesT fsetI0 hide0. Qed.

End TrivialFreeRestriction.

Section BindR.

Local Open Scope fset_scope.

Variables (T : nominalType) (S : restrType).

Implicit Types (A : {fset name}) (x : T) (xx : {restr T}) (f : T -> S).

Definition bindr A (f : T -> S) (xx : {restr T}) :=
  elimr A (fun A' x => hide A' (f x)) xx.

Lemma bindrE0 A f x : bindr A f (Restr x) = f x.
Proof. by rewrite /bindr elimrE0 hide0. Qed.

Lemma bindrE A f A' x :
  {finsupp A f} ->
  fdisjoint A A' ->
  bindr A f (hide A' (Restr x)) = hide A' (f x).
Proof.
move=> fs_f dis; rewrite /bindr.
have dis': fdisjoint A (A' :&: names x).
  rewrite fdisjointC; move: dis; rewrite fdisjointC.
  by apply: fdisjoint_trans; rewrite fsubsetIl.
have sub : fsubset (names (f x)) (A :|: names x).
  by eapply nom_finsuppP; finsupp.
rewrite hideI [RHS]hideI namesrE elimrE // 1?fdisjointC ?hideP ?fsubsetIr //.
rewrite [LHS]hideI -fsetIA (fsetIC (names x)) fsetIA.
congr hide; apply: fsetIidPl; apply: fsubset_trans (fsubsetIr A' _).
apply: (fsubset_trans (fsetIS A' sub)).
rewrite -[_ :&: names x]fset0U -(fdisjoint_fsetI0 dis) (fsetIC A).
by rewrite -fsetIUr fsetIS // fsubsetxx.
Qed.

Lemma hide_bindr A f A' xx :
  {finsupp A f} ->
  fdisjoint A A' ->
  hide A' (bindr A f xx) = bindr A f (hide A' xx).
Proof.
move=> fs_f disA; case/(restrP A): xx=> [A'' x disA'' sub].
by rewrite hideU !bindrE // 1?fdisjointUr ?disA // hideU.
Qed.

Lemma bindr_irrel A1 A2 f xx :
  {finsupp A1 f} ->
  {finsupp A2 f} ->
  bindr A1 f xx = bindr A2 f xx.
Proof.
case/(restrP (A1 :|: A2)): xx=> A x.
rewrite fdisjointUl=> /andP [dis1 dis2] sub fs1 fs2.
by rewrite !bindrE //.
Qed.

(* FIXME: This is not exactly a lemma about equivariance. *)

Global Instance bindr_eqvar A f : {finsupp A f} -> {finsupp A (bindr A f)}.
Proof.
move=> fs_f s dis xx _ <-; case: xx /(restrP A)=> [A' x dis' sub].
rewrite hide_eqvar Restr_eqvar !bindrE //; first by finsupp.
by rewrite -[A](@renameJ _ s) ?namesfsnE // -1?fdisjoint_eqvar.
Qed.

End BindR.

Section Iso.

Variable T : nominalType.

Definition orestr (xx : {restr option T}) : option {restr T} :=
  bindr fset0 (omap (@Restr T)) xx.

Lemma orestr_hide A xx : orestr (hide A xx) = hide A (orestr xx).
Proof. by rewrite /orestr hide_bindr ?fdisjoint0s. Qed.

Lemma orestrE A x : orestr (hide A (Restr x)) = hide A (omap (@Restr T) x).
Proof. by rewrite /orestr bindrE ?fdisjoint0s. Qed.

Lemma rename_orestr : {eqvar orestr}.
Proof. move=> s x _ <-; rewrite /orestr; finsupp. Qed.

End Iso.

Section Mapr.

Variables T S : nominalType.
Variables (A : {fset name}) (f : T -> S).
Implicit Types (x : T) (xx : {restr T}).

Definition mapr := bindr A (fun x => Restr (f x)).

Lemma maprE0 x : mapr (Restr x) = Restr (f x).
Proof. by rewrite /mapr bindrE0. Qed.

Lemma maprE :
  {finsupp A f} ->
  forall A' x, fdisjoint A A' ->
              mapr (hide A' (Restr x)) = hide A' (Restr (f x)).
Proof. by move=> fs_f A' x dis; rewrite /mapr bindrE ?hiderE ?fsetU0. Qed.

End Mapr.

Section MaprProperties.

Variables T S R : nominalType.

Lemma mapr_id D (xx : {restr T}) : mapr D id xx = xx.
Proof. by case: xx / (restrP D)=> [A x dis sub]; rewrite maprE. Qed.

Lemma mapr_comp D (g : S -> R) (f : T -> S) xx :
  {finsupp D g} -> {finsupp D f} ->
  mapr D (g \o f) xx = mapr D g (mapr D f xx).
Proof.
by move=> fs_g fs_f; case: xx / (restrP D)=> [A x dis sub]; rewrite !maprE.
Qed.

Lemma hide_mapr D A (f : T -> S) xx :
  {finsupp D f} ->
  fdisjoint D A ->
  hide A (mapr D f xx) = mapr D f (hide A xx).
Proof. by move=> fs_f dis; rewrite /mapr hide_bindr. Qed.

Lemma mapr_irrel D1 D2 (f : T -> S) xx :
  {finsupp D1 f} ->
  {finsupp D2 f} ->
  mapr D1 f xx = mapr D2 f xx.
Proof.
move=> fs1 fs2; rewrite /mapr; eapply bindr_irrel=> [{fs2}|{fs1}]; finsupp.
Qed.

(* FIXME: This is not exactly about equivariance. *)
Global Instance mapr_eqvar D (f : T -> S) :
  {finsupp D f} -> {finsupp D (mapr D f)}.
Proof. move=> fs_f; rewrite /mapr; finsupp. Qed.

End MaprProperties.

Section New.

Local Open Scope fset_scope.

Variable T : restrType.

Implicit Types (A : {fset name}) (f : name -> T) (n : name).

Definition new D f := hide (fset1 (fresh D)) (f (fresh D)).

Lemma newE D f n :
  {finsupp D f} -> n \notin D -> new D f = hide (fset1 n) (f n).
Proof.
move=> n_nin_D fs_f; rewrite /new.
move: (fresh _) (freshP D)=> n' n'_nin_D.
pose s := fperm2 n' n.
have dis: finsupp_perm D s.
  rewrite /finsupp_perm (fdisjoint_trans (fsubset_supp_fperm2 _ _)) //.
  by apply/fdisjointP=> n'' /fset2P [->|->] {n''} //.
rewrite -{1 2}(fperm2R n' n : rename s n = n') -hide_eqvar namesnE.
rewrite ?renameJ // fdisjointC.
apply: fdisjoint_trans.
  apply: names_hide.
suff sub': fsubset (names (f n) :\ n) D.
  apply: fdisjoint_trans; first exact: sub'.
  rewrite fdisjointC; exact: dis.
by rewrite fsubD1set fsetUC -namesnE; eapply nom_finsuppP; finsupp.
Qed.

Lemma new_irrel D1 D2 f :
  {finsupp D1 f} -> {finsupp D2 f} -> new D1 f = new D2 f.
Proof.
move: (fresh _) (freshP (D1 :|: D2)) => n.
rewrite in_fsetU => /norP [nin1 nin2] fs1 fs2.
by rewrite (newE fs1 nin1) (newE fs2 nin2).
Qed.

Lemma new_const xx : new (names xx) (fun _ => xx) = xx.
Proof.
rewrite (newE _ (freshP (names xx))).
rewrite hideI -[RHS]hide0; congr hide.
by apply: fdisjoint_fsetI0; rewrite fdisjointC fdisjoints1 freshP.
Qed.

Global Instance new_eqvar s A1 A2 f1 f2 :
  nomR s A1 A2 ->
  {finsupp A1 f1} ->
  nomR s f1 f2 ->
  nomR s (new A1 f1) (new A2 f2).
Proof.
move=> <- {A2} fs_f1 f1f2; move: (fresh _) (freshP A1) => n nin1.
have nin2: rename s n \notin rename s A1.
  rewrite renamefsE renamenE mem_imfset_inj //.
  exact: fperm_inj.
by rewrite (newE _ nin1) (newE _ nin2); finsupp.
Qed.

End New.

Section Trivial.

Variable T : trivialNominalType.

Definition expose (xx : {restr T}) : T :=
  elimr fset0 (fun _ x => x) xx.

Lemma exposeE0 : cancel (@Restr _) expose.
Proof. move=> x; by rewrite /expose elimrE0. Qed.

Lemma exposeE A x : expose (hide A (Restr x)) = x.
Proof.
by rewrite /expose hideI namesrE namesT fsetI0 elimrE ?fdisjoints0 // fsub0set.
Qed.

Lemma rename_expose : {eqvar expose}.
Proof.
move=> s x _ <-; case: x / (restrP fset0) => /= [A x _ _].
by rewrite !exposeE hide_eqvar Restr_eqvar exposeE.
Qed.

End Trivial.

Section OExpose.

Variable T : nominalType.

Definition oexpose (xx : {restr T}) : option T :=
  elimr fset0 (fun A x => if A == fset0 then Some x else None) xx.

Lemma oexposeE0 : pcancel (@Restr _) oexpose.
Proof. move=> x; by rewrite /oexpose elimrE0. Qed.

Lemma oexposeE A x :
  oexpose (hide A (Restr x)) =
  if fdisjoint A (names x) then Some x else None.
Proof.
rewrite hideI namesrE /oexpose /fdisjoint; move: (fsubsetIr A (names x))=> sub.
have ? : {finsupp fset0 (fun (A0 : {fset name}) (x0 : T) => if A0 == fset0 then Some x0 else None)}.
  by move=> ???????? /=; finsupp.
rewrite elimrE ?fdisjoint0s //.
case: (fsetI _ _ =P fset0) => /= [->|]; last by rewrite fdisjoint0s.
by rewrite fdisjoints0.
Qed.

Global Instance oexpose_eqvar : {eqvar oexpose}.
Proof.
move=> s xx _ <-; case: xx / (restrP fset0) => [A x _].
by rewrite hide_eqvar Restr_eqvar !oexposeE => ?; finsupp.
Qed.

End OExpose.

(** Predicate lifting to name restriction. *)

Section PBindR.

Local Open Scope fset_scope.

Variable T : nominalType.

Implicit Types (A : {fset name}) (P : T -> Prop) (x : T) (rx : {restr T}).

Definition pbindr A P rx : Prop :=
  forall A' (x : T), rx = hide A' (Restr x) -> fdisjoint A A' -> P x.

(* FIXME: The finsupp hypothesis is not needed for one of the directions *)
Lemma pbindrE A A' P x :
  {finsupp A P} ->
  fdisjoint A A' ->
  pbindr A P (hide A' (Restr x)) <-> P x.
Proof.
move=> fs_P dis; split; first by apply; eauto.
move=> Px A'' x'' /restr_eqPs [s [dis' sub [eA ex]]] dis''; rewrite -ex.
suffices dis''': finsupp_perm A s by exact/(fs_P _ dis''' x _ erefl).
apply: fdisjoint_trans; first exact: sub.
by rewrite fdisjointUl fdisjointC dis fdisjointC dis''.
Qed.

Lemma hide_pbindr A A' P rx :
  {finsupp A P} ->
  fdisjoint A A' ->
  pbindr A P (hide A' rx) <-> pbindr A P rx.
Proof.
move=> fs_P dis; case/(restrP A): rx=> [A'' x dis' sub].
by rewrite hideU !pbindrE // fdisjointUr dis.
Qed.

Lemma pbindrE0 A P x :
  pbindr A P (Restr x) <-> P x.
Proof.
split.
  by rewrite -[Restr _]hide0; apply; eauto; rewrite fdisjoints0.
move=> Px A' x'; rewrite -[Restr _]hide0.
case/restr_eqP=> /= s; rewrite fsetD0 => dis [_ <-].
by rewrite renameJ.
Qed.

(* XXX: This could be strengthened by assuming some freshness hypothesis
   relating x, A1 and A2 below. *)
Lemma pbindr_impl A1 A2 P1 P2 rx :
  {finsupp A1 P1} ->
  {finsupp A2 P2} ->
  (forall x, P1 x -> P2 x) ->
  pbindr A1 P1 rx -> pbindr A2 P2 rx.
Proof.
case/(restrP (A1 :|: A2)): rx => /= A3 x.
rewrite fdisjointUl => /andP [dis1 dis2] sub fs1 fs2.
by rewrite pbindrE // pbindrE //=; apply.
Qed.

Lemma pbindr_irrel A1 A2 P rx :
  {finsupp A1 P} ->
  {finsupp A2 P} ->
  pbindr A1 P rx -> pbindr A2 P rx.
Proof. by move=> fs1 fs2; apply: pbindr_impl. Qed.

Lemma pbindr_new A1 A2 P (f : name -> {restr T}) :
  {finsupp A1 P} ->
  {finsupp A2 f} ->
  (forall n : name,
      n \notin A1 -> n \notin A2 ->
      pbindr A1 P (f n)) ->
  pbindr A1 P (new A2 f).
Proof.
move=> fs1 fs2 H.
move: (fresh _) (freshP (A1 :|: A2))=> n.
rewrite in_fsetU negb_or => /andP [nin_n1 nin_n2].
rewrite (newE _ nin_n2) hide_pbindr ?fdisjoints1 //.
exact: H.
Qed.

End PBindR.

Section PBindR2.

Local Open Scope fset_scope.

Variable T : nominalType.

Implicit Types (A : {fset name}) (P : T -> Prop) (x : T) (rx : {restr T}).
Implicit Types (R : T -> T -> Prop).

Definition pbindr2 A R rx1 rx2 : Prop :=
  exists rx1x2,
    [/\ rx1 = mapr fset0 (@fst _ _) rx1x2,
        rx2 = mapr fset0 (@snd _ _) rx1x2 &
        pbindr A (fun p => R p.1 p.2) rx1x2].

Lemma pbindr2E0 A R x1 x2 : pbindr2 A R (Restr x1) (Restr x2) <-> R x1 x2.
Proof.
split.
  case; case/(restrP A)=> /= A' [x1' x2'] dis sub.
  rewrite 2?maprE 2?fdisjoint0s //= => H.
  case: H sub => /restr_eq0 [<- dis1] /restr_eq0 [<- dis2] H sub {x1' x2'}.
  move: H; rewrite (_ : A' = fset0) ?hide0 ?pbindrE0 //.
  move/fsetIidPl: sub => <-; apply: fdisjoint_fsetI0.
  by rewrite namespE fdisjointUr dis1.
move=> x1x2; exists (Restr (x1, x2)); rewrite !maprE0; split=> //.
by rewrite pbindrE0.
Qed.

Lemma pbindr2_hide A A' R rx1 rx2 :
  {finsupp A R} ->
  fdisjoint A A' ->
  pbindr2 A R rx1 rx2 ->
  pbindr2 A R (hide A' rx1) (hide A' rx2).
Proof.
move=> fs dis [] /=.
case/(restrP (A :|: A'))=> /= A'' [x1 x2].
rewrite fdisjointUl => /andP [dis1 dis2] sub [].
rewrite 2?maprE ?fdisjoint0s //= pbindrE //= => -> -> x1x2.
exists (hide (A' :|: A'') (Restr (x1, x2))).
rewrite 2?maprE ?fdisjoint0s //= !hideU; split=> //.
by rewrite pbindrE // fdisjointUr dis.
Qed.

Lemma pbindr2_intro A A' R x1 x2 :
  {finsupp A R} ->
  fdisjoint A A' ->
  R x1 x2 ->
  pbindr2 A R (hide A' (Restr x1)) (hide A' (Restr x2)).
Proof. by move=> ???; apply: pbindr2_hide=> //; apply/pbindr2E0. Qed.

Lemma pbindr2_eqvar A R :
  {finsupp A R} ->
  {finsupp A (pbindr2 A R)}.
Proof.
move=> fs.
have {} fs: forall pm rx1 rx2,
    finsupp_perm A pm ->
    pbindr2 A R rx1 rx2 ->
    pbindr2 A R (rename pm rx1) (rename pm rx2).
  move=> pm rx1 rx2 pmP.
  case; case/(restrP A)=> /= A' [x1 x2] dis sub.
  rewrite 2?maprE ?fdisjoint0s //=.
  case=> -> -> {rx1 rx2}; rewrite pbindrE //= => x1x2.
  rewrite 2!hide_eqvar 2!Restr_eqvar.
  (* FIXME: Add equivariance instances for more connectives, like existentials. *)
  exists (hide (rename pm A') (Restr (rename pm x1, rename pm x2))).
  rewrite 2?maprE ?fdisjoint0s //=; split=> //.
  rewrite pbindrE //=.
    by case: (fs pm pmP x1 _ erefl x2 _ erefl); eauto.
  rewrite -[A]namesfsnE in pmP.
  by rewrite -(renameJ pmP) -fdisjoint_eqvar.
move=> pm pmP rx1 _ <- rx2 _ <-; split.
  apply: fs.
rewrite -{2}(renameK pm rx1) -{2}(renameK pm rx2); apply fs.
by rewrite /finsupp_perm supp_inv.
Qed.

Lemma pbindr2_bindr A1 A2 A3 R1 R2 f rx1 rx2 :
  {finsupp A1 R1} ->
  {finsupp A2 R2} ->
  {finsupp A3 f} ->
  (forall x1 x2, R1 x1 x2 -> pbindr2 A2 R2 (f x1) (f x2)) ->
  pbindr2 A1 R1 rx1 rx2 ->
  pbindr2 A2 R2 (bindr A3 f rx1) (bindr A3 f rx2).
Proof.
move=> fs1 fs2 fs3 H.
case; case/(restrP (A1 :|: (A2 :|: A3)))=> /= A4 [x1 x2].
rewrite 2!fdisjointUl; case/and3P=> dis1 dis2 dis3 sub.
rewrite 2?maprE ?fdisjoint0s //=; case=> -> -> {rx1 rx2}.
rewrite pbindrE //= ?bindrE // => x1x2.
by apply: pbindr2_hide; eauto.
Qed.

Lemma pbindr2_bindrL A1 A2 A3 A4 P R1 R2 f rx1 rx2 :
  {finsupp A1 R1} ->
  {finsupp A2 R2} ->
  {finsupp A3 P} ->
  {finsupp A4 f} ->
  (forall x1 x2, P x1 -> R1 x1 x2 -> pbindr2 A2 R2 (f x1) (f x2)) ->
  pbindr A3 P rx1 ->
  pbindr2 A1 R1 rx1 rx2 ->
  pbindr2 A2 R2 (bindr A4 f rx1) (bindr A4 f rx2).
Proof.
move=> fs1 fs2 fs3 fs4 H H1.
case; case/(restrP (A1 :|: (A2 :|: (A3 :|: A4)))) => /= A5 [x1 x2].
rewrite !fdisjointUl => /and4P [d1 d2 d3 d4] sub H2.
case: H2 H1 => -> -> {rx1 rx2}.
rewrite 2?maprE ?fdisjoint0s // ?pbindrE //=.
rewrite ?bindrE // => H2 H1.
by apply: pbindr2_hide; eauto.
Qed.

Lemma pbindr2_new A1 A2 A3 R f1 f2 :
  {finsupp A1 R} ->
  {finsupp A2 f1} ->
  {finsupp A3 f2} ->
  (forall n,
     n \notin A1 ->
     n \notin A2 ->
     n \notin A3 ->
     pbindr2 A1 R (f1 n) (f2 n)) ->
  pbindr2 A1 R (new A2 f1) (new A3 f2).
Proof.
move=> fs1 fs2 fs3 H.
move: (fresh _) (freshP (A1 :|: (A2 :|: A3))) => n.
rewrite !in_fsetU !negb_or => /and3P [nin1 nin2 nin3].
rewrite (newE _ nin2) (newE _ nin3).
apply: pbindr2_hide; first by rewrite fdisjoints1.
by eauto.
Qed.

(* FIXME: Too complicated *)
Lemma pbindr_pbindr2L A P rx1 rx2 :
  {finsupp A P} ->
  pbindr A P rx1 ->
  pbindr2 A (fun x1 _ => P x1) rx1 rx2.
Proof.
case/(restrP (A :|: names rx2)): rx1=> /= A1 x1.
rewrite fdisjointUl => /andP [dis11 dis21] sub1 fs.
rewrite pbindrE // => Px1.
case/(restrP (A :|: names x1)): rx2 dis21=> /= A2 x2.
rewrite fdisjointUl => /andP [dis2 dis12] sub2.
rewrite names_hider namesrE => dis21.
exists (hide (A1 :|: A2) (Restr (x1, x2))).
have {} dis21: fdisjoint (names x2) A1.
  rewrite -[names x2](fsetID _ A2) fdisjointUl dis21 andbT.
  apply: (fdisjoint_trans (fsubsetIr (names x2) A2)).
  rewrite fdisjointC.
  by apply: fdisjoint_trans dis12.
rewrite 2?maprE ?fdisjoint0s //=; split.
- rewrite [RHS]hideI fsetIUl {2}namesrE.
  rewrite fdisjointC in dis12.
  by rewrite (fdisjoint_fsetI0 dis12) fsetU0 [LHS]hideI.
- rewrite [RHS]hideI fsetIUl {1}namesrE.
  rewrite fdisjointC in dis21.
  by rewrite (fdisjoint_fsetI0 dis21) fset0U [LHS]hideI.
by rewrite pbindrE // fdisjointUr dis11.
Qed.

End PBindR2.

Definition restrE0 :=
  (elimrE0, oexposeE0, exposeE0, maprE0, bindrE0, pbindrE0).
