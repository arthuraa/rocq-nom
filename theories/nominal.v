From Coq Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures bound.
From nominal.instances Require Import trivial name function option fsfun mem.
From nominal.instances Require Import fset.
From nominal.support Require Import basic function solver.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

HB.mixin Record DecNominal_isRestriction T of DecNominal T := {
  hide : {fset name} -> T -> T;
  hide_eqvar : Equivariant hide;
  hideI : forall N x, hide N x = hide (N :&: names x)%fset x;
  hideU : forall N1 N2 x, hide N1 (hide N2 x) = hide (N1 :|: N2)%fset x;
  hide0 : forall x, hide fset0 x = x;
  hideP : forall N x, (N :#: names (hide N x))%fset;
}.

#[short(type="restrType")]
HB.structure Definition Restriction :=
  {T of DecNominal T & DecNominal_isRestriction T}.

#[short(type="restrOrdType")]
HB.structure Definition RestrictionOrd :=
  {T of DecNominalOrd T & DecNominal_isRestriction T}.

Global Existing Instance hide_eqvar.

Section RestrictionTheory.

Variable T : restrType.

Local Open Scope fset_scope.

Implicit Types (A : {fset name}) (x : T) (n : T).

Lemma hideD A x : A :#: names x -> hide A x = x.
Proof. by rewrite hideI=> /eqP ->; rewrite hide0. Qed.

Lemma names_hide A x : names (hide A x) :<=: names x :\: A.
Proof.
apply/fsubsetP=> /= n n_in.
have n_nin: n \notin A by move: n_in; apply/contraTN/fdisjointP/hideP.
suff: names (hide A x) :<=: names A :|: names x.
  move/fsubsetP/(_ _ n_in).
  by rewrite in_fsetU in_fsetD namesfsnE (negbTE n_nin).
have ?: finsupp (@hide T) (names A :|: names x) by apply: eqvar_finsupp.
have ?: finsupp A (names A :|: names x).
  apply: finsuppS (fsubsetUl _ _) _; exact: finsupp_names.
have ?: finsupp x (names A :|: names x).
  apply: finsuppS (fsubsetUr _ _) _; exact: finsupp_names.
by apply/names_fsubsetP/app_finsupp2.
Qed.

End RestrictionTheory.

Section OptionRestriction.

Variable T : restrType.

Definition option_hide A := @omap T _ (hide A).

Lemma option_hide_eqvar : Equivariant option_hide.
Proof. rewrite /option_hide; solve_equivariant. Qed.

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
  by apply: fdisjointSl dis; rewrite -fsetDDl fsubDset fsubsetUr.
rewrite [LHS]restrI fsetIUl (fsetIidPl subA') -(fsetID (names x) A').
rewrite ![_ :|: _ :\: _]fsetUC !fsetIUr -!fsetUA !fsetIA.
rewrite !(fsetUidPr (fsubsetIr _ A')) -[_ :&: _](renameK s) fsetI_eqvar.
rewrite renameKV [rename s _]renameJ ?namesfsnE // renameJ //.
rewrite supp_inv fdisjointC namesfsnE; rewrite fdisjointC in dis.
apply: fdisjointSl dis; exact: fsubsetIr.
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
  by apply: fdisjointSl; rewrite fsubsetIl.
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
  rewrite /finsupp_perm (fdisjointSl (fsubset_supp_fperm2 _ _)) //.
  by apply/fdisjointP=> n'' /fset2P [->|->] {n''} //.
rewrite -{1 2}(fperm2R n' n : rename s n = n') -hide_eqvar namesnE.
rewrite ?renameJ // fdisjointC.
apply: fdisjointSl.
  apply: names_hide.
suff sub': fsubset (names (f n) :\ n) D.
  apply: fdisjointSl; first exact: sub'.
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
apply: fdisjointSl; first exact: sub.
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
  apply: (fdisjointSl (fsubsetIr (names x2) A2)).
  rewrite fdisjointC.
  by apply: fdisjointSl dis12.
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
