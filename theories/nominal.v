From Stdlib Require Import Ascii String.

From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype tuple bigop
  generic_quotient.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

From nominal Require Import axioms name structures bound.
From nominal.instances Require Import trivial name function prod option fsfun mem.
From nominal.instances Require Import sub fset.
From nominal.support Require Import basic function solver.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

HB.mixin Record DecNominal_isRestriction T of DecNominal T := {
  hide : {fset name} -> T -> T;
  hide_eqvar : Equivariant hide;
  hideI : forall (N : {fset name}) x,
      hide N x = hide (N :&: names x)%fset x;
  hideU : forall (N1 N2 : {fset name}) x,
      hide N1 (hide N2 x) = hide (N1 :|: N2)%fset x;
  hide0 : forall x, hide fset0 x = x;
  hideP : forall (N : {fset name}) x, (N :#: names (hide N x))%fset;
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

#[short(type="trivialRestrType")]
HB.structure Definition TrivialRestriction :=
  {T of Restriction T & DecNominal_isTrivial T}.

#[short(type="trivialRestrOrdType")]
HB.structure Definition TrivialRestrictionOrd :=
  {T of RestrictionOrd T & DecNominal_isTrivial T}.

HB.factory Record TrivialNominal_isRestriction T of TrivialNominal T := {}.

HB.builders Context T & TrivialNominal_isRestriction T.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (N : {fset name}) (x : T).

Definition thide N x := x.

Instance thide_eqvar : Equivariant thide.
Proof. rewrite /thide; solve_equivariant. Qed.

Lemma thideI N x : thide N x = thide (N :&: names x) x.
Proof. by []. Qed.

Lemma thideU N1 N2 x : thide N1 (thide N2 x) = thide (N1 :|: N2) x.
Proof. by []. Qed.

Lemma thide0 x : thide fset0 x = x.
Proof. by []. Qed.

Lemma thideP N x : N :#: names (thide N x).
Proof. by rewrite /thide namesT fdisjoints0. Qed.

HB.instance Definition _ :=
  DecNominal_isRestriction.Build
    T _ thideI thideU thide0 thideP.

HB.end.

Section TrivialRestrictionTheory.

Variables T : trivialRestrType.

Implicit Types (N : {fset name}) (x : T).

Lemma hideT N x : hide N x = x.
Proof. by rewrite hideI namesT fsetI0 hide0. Qed.

End TrivialRestrictionTheory.

#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build nat.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build bool.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build Prop.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build unit.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build void.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build comparison.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build ascii.
#[hnf] HB.instance Definition _ :=
  TrivialNominal_isRestriction.Build string.

Section OptionRestriction.

Variable T : restrType.

Local Open Scope fset_scope.

Implicit Types (A : {fset name}) (ox : option T).

Definition option_hide A := @omap T _ (hide A).

#[local]
Instance option_hide_eqvar : Equivariant option_hide.
Proof. rewrite /option_hide; solve_equivariant. Qed.

Lemma option_hideI A ox :
  option_hide A ox = option_hide (A :&: names ox) ox.
Proof. by case: ox => [x|] //=; rewrite hideI. Qed.

Lemma option_hideU A1 A2 ox :
  option_hide A1 (option_hide A2 ox) = option_hide (A1 :|: A2) ox.
Proof. by case: ox => [x|] //=; rewrite hideU. Qed.

Lemma option_hide0 ox : option_hide fset0 ox = ox.
Proof. by case: ox => [x|] //=; rewrite hide0. Qed.

Lemma option_hideP N ox : N :#: names (option_hide N ox).
Proof. by case: ox => [x|] //=; rewrite ?hideP ?fdisjoints0. Qed.

HB.instance Definition _ :=
  DecNominal_isRestriction.Build
    (option T)
    _
    option_hideI option_hideU option_hide0 option_hideP.

End OptionRestriction.

HB.instance Definition _ (T : restrOrdType) :=
  Restriction.on (option T).

Section FreeRestr.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalOrdType.

Implicit Types (A D : {fset name}) (x : T).

Record prerestr := PreRestr_ {
  prval :> {fset name} * T;
  _ : prval.1 :<=: names prval.2
}.

Instance prerestr_pred_eqvar :
  Equivariant (fun p : {fset name} * T => p.1 :<=: names p.2).
Proof. solve_equivariant. Qed.

HB.instance Definition _ := [isSub for prval].
#[hnf] HB.instance Definition _ := [Equality of prerestr by <:].
#[hnf] HB.instance Definition _ := [Choice of prerestr by <:].
#[hnf] HB.instance Definition _ := [Ord of prerestr by <:].
#[hnf] HB.instance Definition _ :=
  isSubDecNominal.Build ({fset name} * T)%type _  prerestr _.

Definition PreRestr A x :=
  @PreRestr_ (A :&: names x, x) (fsubsetIr _ _).

Arguments PreRestr : simpl never.

Instance PreRestr_eqvar : Equivariant PreRestr.
Proof.
rewrite /PreRestr; apply/eqvarIf2 => s /= A x.
apply/val_inj; congr pair; solve_rename_eq.
Qed.

Definition prerestr_op (p : prerestr) := (val p).1.

Lemma prerestr_opE A x : prerestr_op (PreRestr A x) = A :&: names x.
Proof. by []. Qed.

Global Instance prerestr_op_eqvar : Equivariant prerestr_op.
Proof. rewrite /prerestr_op; solve_equivariant. Qed.

Record restr := Restr_ {bound_of_restr : {bound prerestr_op}}.
Definition restr_of of phant T := restr.
Identity Coercion restr_of_restr : restr_of >-> restr.
Notation "{ 'restr' T }" := (@restr_of (Phant T))
  (at level 0, format "{ 'restr'  T }") : type_scope.

#[hnf] HB.instance Definition _ := [isNew for bound_of_restr].
#[hnf] HB.instance Definition _ := [Equality of restr by <:].
#[hnf] HB.instance Definition _ := [Choice of restr by <:].
#[hnf] HB.instance Definition _ := [Ord of restr by <:].

Implicit Types (s : {fperm name}) (xx : {restr T}).

Fact restr_key : unit. Proof. exact: tt. Qed.
Definition Restr : {fset name} -> T -> {restr T} :=
  locked_with restr_key (fun A x =>
    Restr_ (bind (PreRestr A x))).
Canonical Restr_unlockable := [unlockable of Restr].

Lemma RestrI A x : Restr A x = Restr (A :&: names x) x.
Proof.
rewrite [Restr]unlock /=; congr (Restr_ (bind _)); apply: val_inj=> /=.
by rewrite -fsetIA fsetIid.
Qed.

Lemma Restr_eqP A1 x1 A2 x2 :
  (exists2 s : {fperm name},
     supp s :#: names x1 :\: A1 &
     (rename s (A1 :&: names x1), rename s x1) =
     (A2 :&: names x2, x2))
  <-> Restr A1 x1 = Restr A2 x2.
Proof.
rewrite [Restr]unlock; split.
- case=> s dis [e1 e2]; apply/val_inj; rewrite /= -bind_eqP prerestr_opE.
  exists s; last by apply/val_inj; congr pair.
  rewrite -names_val /= fsetDUl /= namesfsnE fsetDv fset0U.
  by rewrite fsetDIr fsetDv fsetU0.
- case; rewrite -bind_eqP prerestr_opE.
  rewrite -!names_val /= namespE /= fsetDUl /= namesfsnE fsetDv fset0U.
  rewrite fsetDIr fsetDv fsetU0=> - [s dis /(congr1 val) /= <-].
  by exists s.
Qed.

Lemma Restr_eqPs A1 x1 A2 x2 :
  (exists s, [/\ supp s :#: names x1 :\: A1,
                 supp s :<=: A1 :|: A2 &
                 (rename s (A1 :&: names x1), rename s x1) =
                 (A2 :&: names x2, x2)])
  <-> Restr A1 x1 = Restr A2 x2.
Proof.
rewrite [Restr]unlock /= /prerestr_opE /=; split.
- case=> s [dis sub [e1 e2]]; apply/val_inj; rewrite /= -bind_eqP.
  exists s; last by apply/val_inj; congr pair.
  rewrite -names_val /= fsetDUl /= namesfsnE fsetDv fset0U.
  by rewrite fsetDIr fsetDv fsetU0.
- case; rewrite -bind_eqPs -!names_val /= namespE /= fsetDUl /= namesfsnE.
  rewrite fsetDv fset0U fsetDIr fsetDv fsetU0.
  case=> s [dis sub /(congr1 val) /= <-].
  exists s; split=> //; apply: fsubset_trans; first exact: sub.
  by rewrite fsetUSS // fsubsetIl.
Qed.

Fact restr_rename_key : unit. Proof. exact: tt. Qed.

Definition restr_rename : {fperm name} -> {restr T} -> {restr T} :=
  locked_with restr_rename_key (fun s xx =>
    Restr_ (rename s (bound_of_restr xx))).

Canonical restr_rename_unlockable := [unlockable of restr_rename].

HB.instance Definition _ := hasRenaming.Build {restr T} restr_rename.

Lemma restr_renameA : ren_associative {restr T}.
Proof.
move=> s1 s2 [x]; rewrite /rename /= [restr_rename]unlock /=.
congr Restr_; exact: renameA.
Qed.

Fact restr_names_key : unit. Proof. exact: tt. Qed.

Definition restr_names : {restr T} -> {fset name} :=
  locked_with restr_names_key (fun xx => names (bound_of_restr xx)).

Canonical restr_names_unlockable := [unlockable of restr_names].

Lemma restr_namesP xx : minsupp xx (restr_names xx).
Proof.
case: xx => x; have [fs ms] := namesP x.
rewrite [restr_names]unlock; split.
- move=> s /= /fs e.
  by rewrite /rename /= [restr_rename]unlock /= e.
- move=> N /= fs'; apply: ms => s /fs'.
  by rewrite {1}/rename /= [restr_rename]unlock; case.
Qed.

HB.instance Definition _ :=
  isDecNominal.Build {restr T} restr_renameA restr_namesP.

CoInductive urestr_spec D A x : {fset name} * T -> Prop :=
| URestrSpec s
  of D :#: rename s A
  & supp s :#: names x :\: A
  & supp s :#: D
  : urestr_spec D A x (rename s A, rename s x).

Lemma urestrP D A x :
  D :#: A ->
  A :<=: names x ->
  urestr_spec D A x (val (unbind D (val (Restr A x)))).
Proof.
move=> dis /fsetIidPl e; move: (unbindP D (val (Restr A x))).
rewrite [Restr]unlock /=.
case: ubindP; first by rewrite /= /prerestr_op /= e.
move=> //= s; rewrite -names_val /prerestr_op /= e.
rewrite {1}/names /= fsetDUl /= namesfsnE fsetDv fset0U.
move=> dis_s sub disD; exact: URestrSpec.
Qed.

Lemma urestrP0 A x :
  A :<=: names x ->
  urestr_spec fset0 A x (val (unbind fset0 (val (Restr A x)))).
Proof. exact: urestrP (fdisjoint0s _). Qed.

CoInductive restr_spec D : {restr T} -> Prop :=
| RestrSpec A x of D :#: A & A :<=: names x
  : restr_spec D (Restr A x).

Lemma restrP D xx : restr_spec D xx.
Proof.
case: xx => xx; rewrite -[xx](unbindK D).
case: (unbind _ _) (unbindP D xx) => {xx} - [A x] /= sub dis.
rewrite (_ : {| bound_of_restr := _ |} = Restr A x); first exact: RestrSpec.
rewrite [Restr]unlock; apply: val_inj => /=; congr bind.
apply: val_inj => /=; congr pair.
by apply/esym/fsetIidPl.
Qed.

Lemma namesrE A x : names (Restr A x) = names x :\: A.
Proof.
rewrite -[RHS]fset0U -(fsetDv (names x)) -fsetDIr fsetIC RestrI.
move: (A :&: names x) (fsubsetIr A (names x))=> {} A subA.
rewrite [Restr]unlock {1}/names /= [restr_names]unlock /=.
rewrite namesbE /= /prerestr_op /= -names_val fsetDUl /=.
by rewrite namesfsnE fsetDv fset0U fsetIC fsetDIr fsetDv fset0U.
Qed.

#[global] Instance Restr_eqvar : Equivariant Restr.
Proof.
rewrite [Restr]unlock; apply: eqvarIf2 => /= s A x.
rewrite {1}/rename /= [restr_rename]unlock /=.
congr Restr_. solve_rename_eq.
Qed.

Section Elim.

Variable S : restrType.
Variable f : {fsfun T -> S}.

Definition g : {fsfun prerestr -> S} :=
  @FSFun _ _
    (fun (px : prerestr) => hide (val px).1 (f (val px).2))
    ltac:(solve_finsupp).

Lemma g_binds N px :
  finsupp g N ->
  N :#: prerestr_op px ->
  names (g px) :#: prerestr_op px.
Proof.
rewrite /prerestr_op; case: px => [[Ax x] /= xP] f'_N dis.
by rewrite fdisjointC hideP.
Qed.

Definition elimr (xx : {restr T}) : S :=
  elimb g_binds (bound_of_restr xx).

Lemma elimrE (Af Ax : {fset name}) x :
  finsupp f Af ->
  Af :#: Ax ->
  elimr (Restr Ax x) = hide Ax (f x).
Proof.
move=> fs_f dis; have fs_g: finsupp g Af.
  move=> s s_Af; apply/fsfun_val_inj.
  apply: funER; case => [[Ay y] /= yP]; solve_rename_eq.
rewrite /elimr [Restr]unlock /= (elimbE _ _ fs_g); last first.
  by rewrite /prerestr_op /= (fdisjointSr _ dis) // fsubsetIl.
rewrite /g /= [LHS]hideI [RHS]hideI; congr hide.
apply/eqP; rewrite eqEfsubset -[Ax :&: _ :&: _]fsetIA fsetIS ?fsubsetIr //=.
have fx_ub: names (f x) :<=: Af :|: names x.
  apply/names_fsubsetP; apply: app_finsupp.
  - rewrite finsupp_eqv_inj //; last exact: fsfun_val_inj.
    apply: finsuppS fs_f; exact: fsubsetUl.
  - exact/names_fsubsetP/fsubsetUr.
rewrite fsetIA fsubsetI fsubsetIr andbT -[Ax :&: names x]fset0U.
by rewrite -(fdisjoint_fsetI0 dis) [Af :&: Ax]fsetIC -fsetIUr fsetIS.
Qed.

End Elim.

End FreeRestr.

Notation "{ 'restr' T }" := (restr_of (Phant T))
  (at level 0, format "{ 'restr'  T }") : type_scope.

Module FreeRestrRestr.

Section Def.

Variables T : decNominalOrdType.

Open Scope fset_scope.
Open Scope fperm_scope.

Implicit Types (A : {fset name}) (x : T) (xx : {restr T}).

Definition hide A xx :=
  let: (A', x) := val (unbind fset0 (val xx)) in
  Restr (A :|: A') x.

Lemma hideE A A' x : hide A (Restr A' x) = Restr (A :|: A') x.
Proof.
rewrite /hide (RestrI A') (RestrI (_ :|: _)) fsetIUl.
move: (A' :&: names x) (fsubsetIr A' (names x)) => /= {} A' subA'.
case: (urestrP0 subA')=> s _ dis _.
rewrite -{1}(renameKV s A) -!rename_funEV2 finsupp_names; last first.
  rewrite namesrE fsetUC fdisjointC; rewrite fdisjointC in dis.
  by apply: fdisjointSl dis; rewrite -fsetDDl fsubDset fsubsetUr.
rewrite [LHS]RestrI fsetIUl (fsetIidPl subA') -(fsetID (names x) A').
rewrite ![_ :|: _ :\: _]fsetUC !fsetIUr -!fsetUA !fsetIA.
rewrite !(fsetUidPr (fsubsetIr _ A')) -[_ :&: _](renameK s).
rewrite [rename _ (_ :&: _)]rename_funEV2.
rewrite renameKV [rename s _]renameJ ?namesfsnE // renameJ //.
rewrite supp_inv fdisjointC namesfsnE; rewrite fdisjointC in dis.
apply: fdisjointSl dis; exact: fsubsetIr.
Qed.

Instance hide_eqvar : Equivariant hide.
Proof.
apply/eqvarIf2 => /= s A xx; case/(restrP fset0): xx=> A' x _ sub.
rewrite rename_funEV2 !hideE; solve_rename_eq.
Qed.

Lemma hideI A xx : hide A xx = hide (A :&: names xx) xx.
Proof.
case/(restrP fset0): xx => A' x _ sub; rewrite !hideE.
rewrite namesrE [LHS]RestrI fsetIUl (fsetIidPl sub); congr Restr.
rewrite -{1}(fsetID (names x) A') [in A :&: _]fsetUC fsetIUr -fsetUA.
by rewrite fsetIA (fsetUidPr (fsubsetIr _ _)).
Qed.

Lemma hideU A1 A2 xx : hide A1 (hide A2 xx) = hide (A1 :|: A2) xx.
Proof.
by case/(restrP fset0): xx => A'' x _ _; rewrite !hideE fsetUA.
Qed.

Lemma hide0 xx : hide fset0 xx = xx.
Proof.
by case/(restrP fset0): xx => A x _ sub; rewrite hideE fset0U.
Qed.

Lemma hideP A xx : A :#: names (hide A xx).
Proof.
case/(restrP fset0): xx => A' x _ sub.
rewrite hideE namesrE fdisjointC; apply/fsetDidPl.
by rewrite fsetDDl -fsetUA [A' :|: _]fsetUC fsetUA fsetUid.
Qed.

End Def.

End FreeRestrRestr.

HB.instance Definition _ (T : decNominalOrdType) :=
  DecNominal_isRestriction.Build
    {restr T}
    (@FreeRestrRestr.hide_eqvar T)
    (@FreeRestrRestr.hideI T)
    (@FreeRestrRestr.hideU T)
    (@FreeRestrRestr.hide0 T)
    (@FreeRestrRestr.hideP T).

Section FreeRestrictionTheory.

Variable T : decNominalOrdType.
Local Open Scope fset_scope.
Local Open Scope fperm_scope.
Implicit Types (A : {fset name}) (x : T) (xx : {restr T}).

Lemma hiderE A A' x : hide A (Restr A' x) = Restr (A :|: A') x.
Proof. exact: FreeRestrRestr.hideE. Qed.

Lemma names_hider A xx : names (hide A xx) = names xx :\: A.
Proof.
case/(restrP fset0): xx=> A' x _ sub.
by rewrite hiderE !namesrE fsetDDl fsetUC.
Qed.

Section Elim.

Variable S : restrType.
Implicit Types f : {fsfun T -> S}.

Lemma elimrEeq f Ax x :
  Equivariant f ->
  elimr f (Restr Ax x) = hide Ax (f x).
Proof.
by move=> /equivariantP fsf; rewrite (elimrE _ fsf) // fdisjoint0s.
Qed.

Lemma hide_elimr (f : {fsfun T -> S}) A Af xx :
  finsupp f Af ->
  A :#: Af ->
  hide A (elimr f xx) = elimr f (hide A xx).
Proof.
move=> fsf dis.
case: (restrP (A :|: Af) xx) => Ax x.
rewrite fdisjointUl; case/andP => dis_A dis_f Ax_x.
rewrite (elimrE _ fsf) // hiderE hideU.
by rewrite (elimrE _ fsf) // fdisjointUr fdisjointC dis.
Qed.

Lemma hide_elimr_eq (f : {fsfun T -> S}) A xx :
  Equivariant f ->
  hide A (elimr f xx) = elimr f (hide A xx).
Proof.
by move=> /equivariantP fsf; rewrite (hide_elimr _ fsf) // fdisjoints0.
Qed.

#[global] Instance elimr_eqvar : Equivariant (@elimr T S).
Proof.
apply/eqvarIf2 => /= s f xx; have [Af fsf] := nominalP f.
case: (restrP Af xx) => Ax x dis Ax_x.
rewrite (elimrE _ fsf) //.
have -> : rename s (Restr Ax x) = Restr (rename s Ax) (rename s x).
  solve_rename_eq.
have fsf' : finsupp (rename s f) (rename s Af) by exact: finsupp_rename.
have e_dis : rename s Af :#: rename s Ax = Af :#: Ax.
  rewrite -[RHS](renameT s). solve_rename_eq.
move: (dis); rewrite -e_dis => dis'.
rewrite (elimrE _ fsf') //; solve_rename_eq.
Qed.

End Elim.

Lemma Restr_eq0 A x1 x2 :
  Restr fset0 x1 = Restr A x2 -> x1 = x2 /\ A :#: names x1.
Proof.
case/Restr_eqP=> s.
rewrite fsetD0 fset0I renameJ ?namesfs0 ?fdisjoints0 // => dis.
by rewrite renameJ // /fdisjoint => - [-> ->]; split.
Qed.

Lemma Restr_inj : injective (@Restr T fset0).
Proof. by move=> x1 x2 /Restr_eq0 [? _]. Qed.

End FreeRestrictionTheory.

Section TrivialFreeRestriction.

Variable (T : trivialNominalOrdType).

Implicit Types (s : {fperm name}) (A : {fset name}) (x : T) (xx : {restr T}).

Lemma restr_renameT s xx : rename s xx = xx.
Proof.
case/(restrP fset0): xx => A x _; rewrite namesT fsubset0 => /eqP ->.
by rewrite -[x in RHS](renameT s); solve_rename_eq.
Qed.

#[hnf]
HB.instance Definition _ :=
  DecNominal_isTrivial.Build (restr_of (Phant T)) restr_renameT.

End TrivialFreeRestriction.

Section Iso.

Variable T : decNominalOrdType.

Definition orestr_body : {fsfun option T -> option {restr T}} :=
  (@FSFun _ _ (omap (@Restr T fset0)) ltac:(solve_finsupp)).

#[local] Instance orestr_body_eqvar : Equivariant orestr_body.
Proof. solve_equivariant. Qed.

Definition orestr (xx : {restr option T}) : option {restr T} :=
  elimr orestr_body xx.

Lemma orhide A xx : orestr (hide A xx) = hide A (orestr xx).
Proof. by rewrite /orestr hide_elimr_eq. Qed.

Lemma orestrE A x : orestr (Restr A x) = hide A (omap (Restr fset0) x).
Proof. by rewrite /orestr elimrEeq. Qed.

Lemma rename_orestr : Equivariant orestr.
Proof. rewrite /orestr; solve_equivariant. Qed.

End Iso.

Section Mapr.

Variables T S : decNominalOrdType.
Implicit Types (x : T) (xx : {restr T}).

Program Definition mapr_body_inner (f : {fsfun T -> S}) : {fsfun T -> {restr S}} :=
  @FSFun _ _ (fun x => Restr fset0 (f x)) _.

Next Obligation.
abstract solve_finsupp.
Qed.

#[local] Instance mapr_body_inner_eqvar : Equivariant mapr_body_inner.
Proof. rewrite /mapr_body_inner.
solve_equivariant.

Definition mapr_body : {fsfun {fsfun T -> S} -> {fsfun T -> {restr S}}} :=
  @FSFun _ _ mapr_body_inner ltac:(solve_finsupp).



fun f => @FSFun _ _ (fun x => Restr fset0 (f x)) ltac:(solve_finsupp)) ltac:(solve_finsupp).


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
