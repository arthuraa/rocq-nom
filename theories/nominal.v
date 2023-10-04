From Coq Require Import Ascii String.
From Coq Require Import Logic.FunctionalExtensionality.
From Coq Require Import Logic.PropExtensionality.
From Coq Require Import Logic.Description.

From HB Require Import structures.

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

Lemma memE (T : Type) (p q : mem_pred T) :
  (forall x, in_mem x p = in_mem x q) ->
  p = q.
Proof.
case: p q => [p] [q] e; congr Mem; apply/funE => x.
exact: (e x).
Qed.

CoInductive name : Type := Name of nat.

Definition nat_of_name (n : name) := let: Name n := n in n.

#[hnf] HB.instance Definition _ := [isNew for nat_of_name].
#[hnf] HB.instance Definition _ := [Equality of name by <:].
#[hnf] HB.instance Definition _ := [Choice of name by <:].
#[hnf] HB.instance Definition _ := [Countable of name by <:].
#[hnf] HB.instance Definition _ := [Ord of name by <:].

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

Lemma freshkP k ns : freshk k ns :#: ns.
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
Axiom avoidP : forall D A, (avoid D A @: A) :#: D.
Axiom supp_avoid : forall D A, supp (avoid D A) :#: (A :\: D).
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

Lemma avoidP D A : (avoid D A @: A) :#: D.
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

Lemma supp_avoid D A : supp (avoid D A) :#: (A :\: D).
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

Module RenamingProps.

Section Properties.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition left_id T (r : {fperm name} -> T -> T) :=
  forall x, r 1 x = x.

Definition associative T (r : {fperm name} -> T -> T) :=
  forall s1 s2 x, r s1 (r s2 x) = r (s1 * s2) x.

Variable (T : Type) (rename : {fperm name} -> T -> T).

Implicit Types (x y z : T) (s : {fperm name}) (N : {fset name}).
Implicit Types (n : name).

Hypothesis rA : associative rename.

Definition finsupp x N :=
  forall s, supp s :#: N -> rename s x = x.

Definition finsupp2 x N :=
  forall n n',
    n \notin N -> n' \notin N -> rename (fperm2 n n') x = x.

Lemma rename1 x : (exists N, finsupp x N) -> rename 1 x = x.
Proof. by case=> [? ->]; rewrite // supp1 fdisjoint0s. Qed.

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

Definition finsupp_lb x N :=
  forall N', finsupp x N' -> fsubset N N'.

Definition finsupp_lb2 x N :=
  forall n n', n \in N -> rename (fperm2 n n') x = x -> n' \in N.

Definition minsupp x N :=
  finsupp x N /\ finsupp_lb x N.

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

End Properties.

End RenamingProps.

HB.mixin Record hasRenaming T := {
  rename : {fperm name} -> T -> T;
  rename1 : RenamingProps.left_id rename;
  renameA : RenamingProps.associative rename;
}.

#[short(type="renamingType")]
HB.structure Definition Renaming := {T of hasRenaming T}.

#[short(type="renamingOrdType")]
HB.structure Definition RenamingOrd :=
  {T of hasRenaming T & Ord.Ord T}.

Section RenamingTheory.

Variable T : renamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (x : T) (n : name) (N : {fset name}).

Lemma renameK s : cancel (@rename T s) (@rename T s^-1).
Proof. by move=> x; rewrite renameA fperm_mulVs rename1. Qed.

Lemma renameKV s : cancel (@rename T s^-1) (rename s).
Proof. by move=> x; rewrite renameA fperm_mulsV rename1. Qed.

Lemma rename_inj s : injective (@rename T s).
Proof. exact: (can_inj (renameK s)). Qed.

End RenamingTheory.

Prenex Implicits renameA rename1 renameK renameKV rename_inj.

Definition finsupp (T : renamingType) (x : T) N :=
  RenamingProps.finsupp (@rename T) x N.

Definition finsupp2 (T : renamingType) (x : T) N :=
  RenamingProps.finsupp2 (@rename T) x N.

Definition finsupp_lb (T : renamingType) (x : T) N :=
  RenamingProps.finsupp_lb (@rename T) x N.

Definition finsupp_lb2 (T : renamingType) (x : T) N :=
  RenamingProps.finsupp_lb2 (@rename T) x N.

Definition minsupp (T : renamingType) (x : T) N :=
  RenamingProps.minsupp (@rename T) x N.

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
Proof. apply: RenamingProps.finsupp2_finsupp; exact: renameA. Qed.

Lemma finsuppS x N1 N2 : N1 :<=: N2 -> finsupp x N1 -> finsupp x N2.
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

Lemma finsupp_lb_finsupp_lb2 x N :
  finsupp x N ->
  finsupp_lb x N ->
  finsupp_lb2 x N.
Proof.
move=> fs ms n n' n_N fix_x.
have [//|n'_N] := boolP (n' \in N).
have fs' := @finsupp_rename _ _ (fperm2 n n') fs; rewrite fix_x in fs'.
have n_N': n \notin fperm2 n n' @: N.
  rewrite -{1}(fperm2R n n') mem_imfset_inj //; exact: fperm_inj.
have /fsubsetP/(_ _ n_N) := ms _ fs'; by rewrite (negbTE n_N').
Qed.

Lemma finsupp_lb2_minsupp x N :
  finsupp x N ->
  finsupp_lb2 x N ->
  minsupp x N.
Proof.
by move=> fs ms; apply: RenamingProps.finsupp_lb2_minsupp.
Qed.

Lemma minsupp0 x : finsupp x fset0 -> minsupp x fset0.
Proof. by move=> ?; split => // N _; rewrite fsub0set. Qed.

Lemma minsuppP x N : minsupp x N ->
  forall N', reflect (finsupp x N') (N :<=: N').
Proof.
move=> [x_N minN] N'; apply/(iffP idP); last exact: minN.
move=> N_N'; exact: finsuppS x_N.
Qed.

End Support.

Class Equivariant (T : renamingType) (x : T) :=
  equivariantP : finsupp x fset0.

Lemma eqvarI (T : renamingType) (x : T) :
  (forall s, rename s x = x) ->
  Equivariant x.
Proof. move=> e s _; exact: e. Qed.

Lemma rename0 (T : renamingType) (x : T) s :
  Equivariant x -> rename s x = x.
Proof. by apply; rewrite fdisjoints0. Qed.

Section RenameFunction.

Variables T S : renamingType.

Implicit Types (s : {fperm name}) (x y : T) (f : T -> S).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition rename_fun s f x := rename s (f (rename s^-1 x)).

Lemma rename_fun1 : RenamingProps.left_id rename_fun.
Proof.
by move=> ?; apply: funE => ?; rewrite /rename_fun fperm1V !rename1.
Qed.

Lemma rename_funA : RenamingProps.associative rename_fun.
Proof.
move=> s1 s2 f; apply: funE => ?.
by rewrite /rename_fun !renameA fperm_inv_mul.
Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (T -> S) rename_fun1 rename_funA.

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

Lemma funER (T S : renamingType) s (f g : T -> S) :
  (forall x, rename s (f x) = g (rename s x)) ->
  rename s f = g.
Proof.
move=> efg; apply: funE => x.
by rewrite -[x](renameKV s) rename_funE efg.
Qed.

Lemma eqvarIf (T S : renamingType) (f : T -> S) :
  (forall s x, rename s (f x) = f (rename s x)) ->
  Equivariant f.
Proof.
move=> e; apply/eqvarI=> s; apply/funER=> x; exact: e.
Qed.

Lemma eqvarIf2 (T S R : renamingType) (f : T -> S -> R) :
  (forall s x y, rename s (f x y) = f (rename s x) (rename s y)) ->
  Equivariant f.
Proof.
move=> e; apply/eqvarI=> s; do 2![apply/funER=> ?]; exact: e.
Qed.

Lemma eqvarIf3 (T S R U : renamingType) (f : T -> S -> R -> U) :
  (forall s x y z, rename s (f x y z) =
                     f (rename s x) (rename s y) (rename s z)) ->
  Equivariant f.
Proof.
move=> e; apply/eqvarI=> s; do 3![apply/funER=> ?]; exact: e.
Qed.

HB.mixin Record Renaming_isNominal T of Renaming T := {
  nominalP : forall x : T, exists N, finsupp x N;
}.

#[short(type="nominalType")]
HB.structure Definition Nominal :=
  {T of Renaming_isNominal T & Renaming T}.

HB.factory Record isNominal T := {
  rename : {fperm name} -> T -> T;
  renameA : RenamingProps.associative rename;
  nominalP : forall x : T, exists N, RenamingProps.finsupp rename x N;
}.

HB.builders Context T of isNominal T.

HB.instance Definition _ :=
  hasRenaming.Build T (fun x => RenamingProps.rename1 (nominalP x)) renameA.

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

Section DecNominalTheory.

Variable T : decNominalType.

Implicit Types (s : {fperm name}) (x : T) (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma finsupp_names x : finsupp x (names x).
Proof. by case: (namesP x). Qed.

Lemma finsupp2_names x : finsupp2 x (names x).
Proof. apply: finsupp_finsupp2; exact: finsupp_names. Qed.

Lemma finsupp_lb_names x : finsupp_lb x (names x).
Proof. by case: (namesP x). Qed.

Lemma finsupp_lb2_names x : finsupp_lb2 x (names x).
Proof.
apply: finsupp_lb_finsupp_lb2; [exact: finsupp_names|exact: finsupp_lb_names].
Qed.

(* TODO: Rename this *)

Lemma mem_names' n x :
  reflect (forall n', rename (fperm2 n n') x = x -> n' \in names x)
          (n \in names x).
Proof.
apply/(iffP idP); first by move=> n_in n'; apply: finsupp_lb2_names.
by apply; rewrite fperm2xx rename1.
Qed.

(* TODO: Mark as deprecated *)
Lemma renameJ s x : supp s :#: names x -> rename s x = x.
Proof. exact: finsupp_names. Qed.

(* TODO: Rename to names_eq0P *)
Lemma names0P x : reflect (forall s, rename s x = x) (names x == fset0).
Proof.
apply/(iffP eqP).
  by move=> eq0 s; rewrite renameJ // eq0 fdisjointC fdisjoint0s.
move=> reE; apply/eqP; rewrite eqEfsubset fsub0set andbT.
apply/fsubsetP=> n inN; move: (reE (fperm2 n (fresh (names x)))).
by move/(finsupp_lb2_names inN); apply/contraTT; rewrite freshP.
Qed.

Lemma eq_in_renameN s1 s2 x :
  {in names x, s1 =1 s2} ->
  rename s1 x = rename s2 x.
Proof. apply: eq_in_rename; exact: finsupp_names. Qed.

Lemma renamePN s x : rename s x = rename (fperm s (names x)) x.
Proof. apply: renameP; exact: finsupp_names. Qed.

Lemma names_fsubsetP x N : reflect (finsupp x N) (names x :<=: N).
Proof. exact: (minsuppP (namesP x)). Qed.

Lemma names0 x : Equivariant x -> names x = fset0.
Proof. by move=> eqv_x; apply/eqP/names0P=> s; rewrite rename0. Qed.

End DecNominalTheory.

Section DecNominalOrdTheory.

Variable T : decNominalOrdType.

Implicit Types (s : {fperm name}) (x : T) (n : name).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Lemma mem_names n x (X : {fset name}) :
  (forall n', n' \notin X -> rename (fperm2 n n') x != x) ->
  n \in names x.
Proof.
move/(_ (fresh (names x :|: X)))=> h; move: (freshP (names x :|: X)).
rewrite in_fsetU negb_or=> /andP [P /h {h}].
by apply: contraNT=> Pn; apply/eqP; rewrite finsupp2_names.
Qed.

End DecNominalOrdTheory.

HB.factory Record isDecNominal T := {
  rename : {fperm name} -> T -> T;
  names : T -> {fset name};
  renameA : RenamingProps.associative rename;
  namesP : forall x : T, RenamingProps.minsupp rename x (names x);
}.

HB.builders Context T of isDecNominal T.

Lemma rename1 : RenamingProps.left_id rename.
Proof.
move=> x; apply: RenamingProps.rename1; exists (names x).
by case: (namesP x).
Qed.

Implicit Types x : T.

HB.instance Definition _ :=
  hasRenaming.Build T rename1 renameA.

Lemma nominalP x : exists N, finsupp x N.
Proof. by exists (names x); case: (namesP x). Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build T nominalP.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build T namesP.

HB.end.

Section NameNominal.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types (s : {fperm name}) (n : name).

Definition name_rename s n := s n.

Definition name_names n := fset1 n.

Lemma name_renameA : RenamingProps.associative name_rename.
Proof. by rewrite /name_rename; move=> ???; rewrite fpermM. Qed.

Lemma name_namesP n :
  RenamingProps.minsupp name_rename n (name_names n).
Proof.
rewrite /name_rename /name_names.
apply: RenamingProps.finsupp_lb2_minsupp.
- by move=> s; rewrite fdisjoints1 mem_suppN => /eqP ->.
- by move=> n1 n2 /fset1P <-{n}; rewrite in_fset1 fperm2L=> ->.
Qed.

#[hnf]
HB.instance Definition _ :=
  isDecNominal.Build name name_renameA name_namesP.

Lemma renamenE s n : rename s n = s n. Proof. by []. Qed.

Lemma namesnE n : names n = fset1 n.
Proof. by []. Qed.

Lemma namesnP n' n : reflect (n' = n) (n' \in names n).
Proof. rewrite in_fset1; exact/eqP. Qed.

End NameNominal.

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

Let trivial_rename s x := x.
Let trivial_names x : {fset name} := fset0.

HB.instance Definition _ :=
  @hasRenaming.Build T trivial_rename (fun _ => erefl) (fun _ _ _ => erefl).

Lemma nominalP x : exists N, finsupp x N.
Proof. by exists fset0. Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build T nominalP.

Lemma trivial_names_minsupp x : minsupp x (trivial_names x).
Proof. exact: minsupp0. Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build T trivial_names_minsupp.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build T (fun _ _ => erefl).

HB.end.

#[hnf] HB.instance Definition _ := isTrivialNominal.Build unit.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build bool.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build nat.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build ascii.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build string.
#[hnf] HB.instance Definition _ := isTrivialNominal.Build Prop.

Lemma namesT (T : trivialNominalType) (x : T) : names x = fset0.
Proof. apply/eqP/names0P=> s; exact: renameT. Qed.

Section MemPredRenaming.

Variable T : renamingType.

Implicit Types (p : mem_pred T) (x y : T) (s : {fperm name}).

Definition rename_mem_pred s p : mem_pred T :=
  Mem (rename s (in_mem^~ p)).

Lemma rename_mem_pred1 : RenamingProps.left_id rename_mem_pred.
Proof. by case=> p; congr (Mem _); rewrite rename1. Qed.

Lemma rename_mem_predA : RenamingProps.associative rename_mem_pred.
Proof. by move=> s1 s2 p; congr (Mem _); rewrite -renameA. Qed.

HB.instance Definition _ :=
  hasRenaming.Build (mem_pred T) rename_mem_pred1 rename_mem_predA.

Lemma rename_memE s x p : in_mem (rename s x) (rename s p) = in_mem x p.
Proof. by rewrite /in_mem /= rename_funE. Qed.

Global Instance in_mem_eqvar : Equivariant (@in_mem T).
Proof.
apply/eqvarIf2 => /= s x [p] /=; rewrite /in_mem /= /in_mem /=.
by rewrite rename_funE.
Qed.

Lemma memER s (p q : mem_pred T) :
  (forall x, in_mem x p = in_mem (rename s x) q) ->
  rename s p = q.
Proof.
move=> e; apply/memE=> x.
by rewrite -[x in LHS](renameKV s) rename_memE e renameKV.
Qed.

End MemPredRenaming.

Module CommonSupport.

Section Defs.

Open Scope fset_scope.

Record fs_like : Type := FsLike {
  flval :> {fset name} -> Prop;
  flvalS : forall N1 N2 : {fset name}, N1 :<=: N2 -> flval N1 -> flval N2;
  flval_ex : exists N, flval N;
}.

Definition mk (T : nominalType) (x : T) :=
  @FsLike (finsupp x) (@finsuppS _ x) (nominalP x).

Definition fs_like_True :=
  @FsLike (fun _ => True) (fun _ _ _ H => H) ltac:(by exists fset0).

Definition fs_like_and_def (P Q : fs_like) N := P N /\ Q N.

Lemma fs_like_and_subproof1 P Q N1 N2 :
  N1 :<=: N2 -> fs_like_and_def P Q N1 -> fs_like_and_def P Q N2.
Proof. move=> sub [H1 H2]; split; exact: (flvalS sub). Qed.

Lemma fs_like_and_subproof2 P Q : exists N, fs_like_and_def P Q N.
Proof.
have [N1 PN1] := flval_ex P; have [N2 QN2] := flval_ex Q.
exists (N1 :|: N2); split.
- exact: (flvalS (fsubsetUl N1 N2)).
- exact: (flvalS (fsubsetUr N1 N2)).
Qed.

Definition fs_like_and (P Q : fs_like) :=
  @FsLike (fs_like_and_def P Q)
          (@fs_like_and_subproof1 P Q)
          (@fs_like_and_subproof2 P Q).

Lemma find (Ps : seq fs_like) :
  exists N, foldr and True [seq P N | P : fs_like <- Ps].
Proof.
have [N NP] := flval_ex (foldr fs_like_and fs_like_True Ps).
exists N; elim: Ps => [|P Ps IH] //= in NP *.
by case: NP => ??; split; eauto.
Qed.

End Defs.

End CommonSupport.

Definition BLOCK := True.

Ltac destruct_ands H :=
  simpl in H;
  repeat lazymatch type of H with
  | _ /\ _ => destruct H as [? H]
  | True => clear H
  end.

Ltac collect_finsupps_aux Ps k :=
  lazymatch goal with
  | [ |- BLOCK -> _ ] =>
      intros _;
      let N := fresh "N" in
      let NP := fresh "NP" in
      destruct (CommonSupport.find Ps) as [N NP];
      destruct_ands NP;
      k N
  | [ |- forall x : ?T, _ ] =>
      let x := fresh "x" in
      intros x;
      first [
          let Ps' := constr:(CommonSupport.mk x :: Ps) in
          first [ collect_finsupps_aux Ps' | fail 2 ]
        | collect_finsupps_aux Ps ]
  end.

Ltac collect_finsupps k :=
  generalize (I : BLOCK);
  repeat match goal with
  | [ H : _ |- _ ] => revert H
  end;
  collect_finsupps_aux constr:(Nil CommonSupport.fs_like) k.

Ltac maybe_solve flag t :=
  tryif (guard flag = 1) then solve [t]
  else first [t | shelve].

Ltac simpl_rename_eq_fun strict :=
  lazymatch goal with
  | [ |- rename ?s (fun _ => _) = (fun _ => _) ] =>
      let x := fresh "x" in
      apply: funER;
      intros x;
      simpl;
      simpl_rename_eq strict
  end

with simpl_rename_eq_app strict :=
  lazymatch goal with
  | [ |- rename ?s (?f ?x) = ?f' ?x' ] =>
      rewrite -[LHS]rename_funE;
      let Ef := fresh "Ef" in
      let Ex := fresh "Ex" in
      assert (rename s f = f') as Ef;
      [maybe_solve strict ltac:(simpl_rename_eq strict)|];
      assert (rename s x = x') as Ex;
      [maybe_solve strict ltac:(simpl_rename_eq strict)|];
      rewrite 1?Ef 1?Ex;
      maybe_solve strict reflexivity
  end

with simpl_rename_eq_match strict :=
  lazymatch goal with
  | [ |- rename ?s (match ?x with _ => _ end) =
         match ?y with _ => _ end ] =>
      let Ex := fresh "Ex" in
      assert (rename s x = y) as Ex;
      [maybe_solve strict ltac:(simpl_rename_eq strict)|];
      rewrite -[in RHS]Ex; clear Ex; destruct x; simpl;
      maybe_solve strict ltac:(simpl_rename_eq strict)
  end

with simpl_rename_eq_eqvar strict :=
  lazymatch goal with
  | [ |- rename ?s ?x = ?x :> ?T ] => apply (@rename0 _ x s _)
  end

with simpl_rename_eq strict :=
  simpl;
  (reflexivity || assumption || exact: renameT ||
  lazymatch goal with
  | [ x  : ?T,
      Nx : finsupp ?x ?N,
      s_N : is_true (supp ?s :#: ?N)%fset
      |- rename ?s ?x = ?x ] =>
      exact (Nx s s_N)
  | [ |- rename _ _ = rename _ _ ] =>
      fail 1 "Cannot handle equality between two renamings"
  | [ |- rename ?s ?f = ?g :> ?T ] =>
      first [
          simpl_rename_eq_eqvar strict
        | simpl_rename_eq_app strict
        | simpl_rename_eq_fun strict
        | simpl_rename_eq_match strict
        ]
  | [ |- _ = rename _ _ ] => symmetry
  end).

Ltac solve_rename_eq := simpl_rename_eq ltac:(1).

Ltac simpl_finsupp strict :=
  collect_finsupps ltac:(fun N =>
    match goal with
    | [ |- exists N', finsupp ?x N' ] =>
        let s := fresh "s" in
        let s_N := fresh "s_N" in
        exists N; intros s s_N; simpl_rename_eq strict
    end
  ).

Ltac solve_finsupp := simpl_finsupp ltac:(1).

Ltac simpl_equivariant strict :=
  let s := fresh "s" in
  let s_N := fresh "s_N" in
  intros s s_N;
  simpl_rename_eq strict.

Ltac solve_equivariant := simpl_equivariant ltac:(1).

Class HasFinSupp (T : renamingType) (x : T) :=
  has_finsuppP : exists N, finsupp x N.

Section FinSuppProps.

Variables T S R W : renamingType.

Local Open Scope fset_scope.

Lemma app_finsupp (f : T -> S) x Nf Nx :
  finsupp f Nf -> finsupp x Nx -> finsupp (f x) (Nf :|: Nx).
Proof.
move=> fs_f fs_x s; rewrite fdisjointUr; case/andP => s_Nf s_Nx.
by rewrite -rename_funE (fs_f _ s_Nf) (fs_x _ s_Nx).
Qed.

Lemma app_finsupp_eqv (f : T -> S) x Nx :
  Equivariant f -> finsupp x Nx -> finsupp (f x) Nx.
Proof.
move=> eqv_f; rewrite -{2}[Nx]fset0U.
apply: app_finsupp; exact: equivariantP.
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

Lemma app_minsupp_eqv (f : T -> S) x N :
  Equivariant f -> injective f ->
  minsupp x N -> minsupp (f x) N.
Proof.
move=> eqv_f inj_f [x_N x_N_min]; split; first by exact: app_finsupp_eqv.
by move=> N' x_N'; apply: x_N_min; apply: app_finsupp_eqv_inj.
Qed.

Lemma app_finsupp2 (f : T -> S -> R) x y Nf Nx Ny :
  finsupp f Nf -> finsupp x Nx -> finsupp y Ny ->
  finsupp (f x y) (Nf :|: Nx :|: Ny).
Proof.
move=> fs_f fs_x fs_y s.
rewrite !fdisjointUr -andbA; case/and3P => s_Nf s_Nx s_Ny.
by rewrite -!rename_funE (fs_f _ s_Nf) (fs_x _ s_Nx) (fs_y _ s_Ny).
Qed.

Lemma app_finsupp2_eqv (f : T -> S -> R) x y Nx Ny :
  Equivariant f -> finsupp x Nx -> finsupp y Ny ->
  finsupp (f x y) (Nx :|: Ny).
Proof.
move=> eqv_f.
rewrite -[_ :|: _]fset0U fsetUA.
apply: app_finsupp2; exact: equivariantP.
Qed.

Lemma app_has_finsupp2_eqv (f : T -> S -> R) x y :
  Equivariant f ->
  (exists N, finsupp x N) -> (exists N, finsupp y N) ->
  exists N, finsupp (f x y) N.
Proof.
move=> fs_f [Nx xNx] [Ny yNx]; exists (Nx :|: Ny).
exact: app_finsupp2_eqv.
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
move=> eqv_f inj_f [x_Nx min_Nx] [y_Ny min_Ny]; split.
  exact: app_finsupp2_eqv.
move=> N /app_finsupp2_eqv_inj-/(_ inj_f) [x_N y_N].
by rewrite fsubUset min_Nx // min_Ny.
Qed.

End FinSuppProps.

#[global]
Instance eq_op_eqvar (T : renamingOrdType) : Equivariant (@eq_op T).
Proof.
apply/eqvarIf2 => /= s x y; rewrite inj_eq //; exact: @rename_inj.
Qed.

Section ProdRenamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : renamingType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Definition prod_rename s p := (rename s p.1, rename s p.2).

Lemma prod_rename1 : RenamingProps.left_id prod_rename.
Proof. by rewrite /prod_rename; case=> ??; rewrite /= !rename1. Qed.

Lemma prod_renameA : RenamingProps.associative prod_rename.
Proof. by rewrite /prod_rename; move=> ?? [x y]; rewrite !renameA. Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (T * S)%type prod_rename1 prod_renameA.

Lemma renamepE s p : rename s p = (rename s p.1, rename s p.2).
Proof. by []. Qed.

#[global]
Instance pair_equivariant : Equivariant (@pair T S).
Proof. by apply/eqvarIf2. Qed.

#[global]
Instance fst_equivariant : Equivariant (@fst T S).
Proof. by apply/eqvarIf=> s []. Qed.

#[global]
Instance snd_equivariant : Equivariant (@snd T S).
Proof. by apply/eqvarIf=> s []. Qed.

End ProdRenamingType.

#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on (T * S)%type .

Section ProdNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : nominalType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Lemma prod_nominalP p : exists N, finsupp p N.
Proof.
case: p => x y; apply: app_has_finsupp2_eqv; exact: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (T * S)%type prod_nominalP.

End ProdNominalType.

#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on (T * S)%type.

Section ProdDecNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variables (T S : decNominalType).

Implicit Type (s : {fperm name}).

Implicit Type (p : T * S).

Definition prod_names p := names p.1 :|: names p.2.

Lemma prod_namesP p : minsupp p (prod_names p).
Proof.
case: p => x y; apply: app_minsupp2_eqv; do ?[apply: namesP].
by move=> ???? [].
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (T * S)%type prod_namesP.

Lemma namespE p : names p = names p.1 :|: names p.2.
Proof. by []. Qed.

End ProdDecNominalType.

#[hnf]
HB.instance Definition _ (T S : decNominalOrdType) :=
  DecNominal.on (T * S)%type.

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
  exists N, finsupp (rename s (fsfun_val fs_f)) N.
Proof.
case: fs_f => [f [N fs]]; exists (s @: N); exact: finsupp_rename.
Qed.

Definition rename_fsfun s fs_f :=
  FSFun (rename_fsfun_subproof s fs_f).

Lemma rename_fsfunA : RenamingProps.associative rename_fsfun.
Proof.
move=> s1 s2 f; apply: fsfun_val_inj => /=; exact: renameA.
Qed.

Lemma rename_fsfun_nominalP fs_f :
  exists N, RenamingProps.finsupp rename_fsfun fs_f N.
Proof.
case: fs_f => [f [N fs]]; exists N => s dis; apply: fsfun_val_inj => /=.
exact: fs dis.
Qed.

#[hnf]
HB.instance Definition _ :=
  isNominal.Build {fsfun T -> S} rename_fsfunA rename_fsfun_nominalP.

End FSFun.

Global Instance iter_eqvar (T : renamingType) : Equivariant (@iter T).
Proof.
apply/eqvarIf3=> /= s k f x; elim: k=> [|k IH] //=; solve_rename_eq.
Qed.

Section SeqRenamingType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : renamingType.
Implicit Type (xs : seq T).

Definition seq_rename s xs := map (rename s) xs.

Lemma seq_rename1 : RenamingProps.left_id seq_rename.
Proof.
rewrite /seq_rename => xs.
rewrite -[RHS]map_id; apply: eq_map => x.
by rewrite rename1.
Qed.

Lemma seq_renameA : RenamingProps.associative seq_rename.
Proof.
rewrite /seq_rename.
by move=> ???; rewrite -map_comp (eq_map (@renameA T _ _)).
Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (seq T) seq_rename1 seq_renameA.

Lemma renamesE s xs : rename s xs = map (rename s) xs.
Proof. by []. Qed.

Global Instance nil_eqvar : Equivariant (@nil T).
Proof. by []. Qed.

Global Instance cons_eqvar : Equivariant (@cons T).
Proof. by apply/eqvarIf2. Qed.

Global Instance nth_eqvar : Equivariant (@nth T).
Proof.
apply/eqvarIf3 => s d xs n; rewrite !renamesE.
have [in_xs|nin] := boolP (n < size xs); first by rewrite (nth_map d).
by rewrite -leqNgt in nin; rewrite 2?nth_default // size_map.
Qed.

Global Instance cat_eqvar : Equivariant (@cat T).
Proof. by apply/eqvarIf2=> s xs ys; rewrite 2!renamesE -map_cat. Qed.

Global Instance size_eqvar : Equivariant (@size T).
Proof. by apply/eqvarIf=> s xs; rewrite renamesE size_map. Qed.

Global Instance ncons_eqvar : Equivariant (@ncons T).
Proof. rewrite /ncons; solve_equivariant. Qed.

Global Instance nseq_eqvar: Equivariant (@nseq T).
Proof. rewrite /nseq; solve_equivariant. Qed.

Global Instance take_eqvar : Equivariant (@take T).
Proof.
by apply/eqvarIf2=> s k xs; rewrite renameT renamesE -map_take.
Qed.

Global Instance drop_eqvar : Equivariant (@drop T).
Proof.
by apply/eqvarIf2=> s k xs; rewrite renameT renamesE -map_drop.
Qed.

End SeqRenamingType.

#[hnf]
HB.instance Definition _ (T : renamingOrdType) :=
  Renaming.on (seq T).

Section SeqNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : nominalType.
Implicit Type (xs : seq T).

Lemma seq_renameP xs : exists N, finsupp xs N.
elim: xs => [|x xs IH]; first by exists fset0.
apply: app_has_finsupp2_eqv => //; exact: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (seq T) seq_renameP.

End SeqNominalType.

#[hnf]
HB.instance Definition _ (T : nominalOrdType) :=
  Nominal.on (seq T).

Section SeqDecNominalType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Variable T : decNominalType.
Implicit Type (xs : seq T).

Definition seq_names xs := \bigcup_(x <- xs) names x.

Lemma seq_namesP xs : minsupp xs (seq_names xs).
Proof.
rewrite /seq_names; elim: xs => [|x xs IH] //=.
  by rewrite big_nil; apply: minsupp0.
rewrite big_cons; apply: app_minsupp2_eqv => [???? []||] //.
exact: namesP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (seq T) seq_namesP.

Lemma namessE xs :
  names xs = foldr fsetU fset0 [seq names x | x <- xs].
Proof.
rewrite {1}/names /= /seq_names; elim: xs=> [|x xs IH].
  by rewrite big_nil.
by rewrite big_cons IH.
Qed.

Lemma namess1 x xs : names (x :: xs) = names x :|: names xs.
Proof. by rewrite 2!namessE. Qed.

End SeqDecNominalType.

Global Instance mem_seq_eqvar (T : decNominalOrdType) :
  Equivariant (@mem _ (seq_predType T)).
Proof.
apply/eqvarIf=> /= s xs; apply/memER=> /= x.
rewrite mem_map //; exact: @rename_inj.
Qed.

Lemma namessP (T : decNominalOrdType) n (xs : seq T) :
  reflect (exists2 x, x \in xs & n \in names x) (n \in names xs).
Proof.
rewrite {2}/names/=/seq_names; apply/(iffP idP).
  rewrite big_tnth=> /bigcupP [i _]; eexists; eauto.
  exact/mem_tnth.
move=> [x /(tnthP (in_tuple xs)) [i {x}->]].
by rewrite big_tnth; move: n; apply/fsubsetP/bigcup_sup.
Qed.

Lemma names_nseq (T : decNominalOrdType) k (x : T) :
  names (nseq k x) = if 0 < k then names x else fset0.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP=> n.
  by case/namessP=> [x' /nseqP [-> ->]].
case: ifP=> gt_0; last by rewrite in_fset0.
move=> n_x; apply/namessP; exists x=> //.
by apply/nseqP; split.
Qed.

Global Instance map_eqvar (T S : renamingType) : Equivariant (@map T S).
Proof.
apply/eqvarIf2=> s f xs; rewrite renamesE -map_comp.
by elim: xs => [|x xs IH] //=; rewrite rename_funE IH.
Qed.

Section SumRenamingType.

Variable T S : renamingType.

Implicit Types (x y : T + S) (a : T) (b : S).

Definition sum_rename s x :=
  match x with
  | inl x => inl (rename s x)
  | inr x => inr (rename s x)
  end.

Lemma sum_rename1 : RenamingProps.left_id sum_rename.
Proof. by case=> ? //=; rewrite rename1. Qed.

Lemma sum_renameA : RenamingProps.associative sum_rename.
Proof. by move=> ?? [] x //=; rewrite renameA. Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (T + S)%type sum_rename1 sum_renameA.

Global Instance inl_eqvar : Equivariant (@inl T S).
Proof. exact/eqvarIf. Qed.

Global Instance inr_eqvar : Equivariant (@inr T S).
Proof. exact/eqvarIf. Qed.

End SumRenamingType.

#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on (T + S)%type.

Section SumNominalType.

Variable T S : nominalType.

Lemma sum_rename_nominalP (x : T + S) : exists N, finsupp x N.
Proof.
by case: x => x; apply: app_has_finsupp_eqv; apply: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (T + S)%type sum_rename_nominalP.

End SumNominalType.

#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on (T + S)%type.

Section SumDecNominalType.

Variable T S : decNominalType.

Implicit Types x : T + S.

Definition sum_names x :=
  match x with
  | inl x => names x
  | inr x => names x
  end.

Lemma sum_namesP x : minsupp x (sum_names x).
Proof.
case: x => x; apply: app_minsupp_eqv; do ?[exact: namesP];
by move=> ?? [].
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (T + S)%type sum_namesP.

End SumDecNominalType.

#[hnf]
HB.instance Definition _ (T S : decNominalOrdType) :=
  DecNominal.on (T + S)%type.

Section OptionRenamingType.

Variable T : renamingType.
Implicit Type x : option T.

Definition option_rename s x := omap (rename s) x.

Lemma option_rename1 : RenamingProps.left_id option_rename.
Proof. by case=> //= a; rewrite rename1. Qed.

Lemma option_renameA : RenamingProps.associative option_rename.
Proof. by move=> ?? [] //= a; rewrite renameA. Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (option T) option_rename1 option_renameA.

Lemma renameoE s x : rename s x = omap (rename s) x.
Proof. by []. Qed.

Global Instance Some_eqvar : Equivariant (@Some T).
Proof. exact/eqvarIf. Qed.

Global Instance None_eqvar : Equivariant (@None T).
Proof. by []. Qed.

Global Instance isSome_eqvar : Equivariant (@isSome T).
Proof. by apply/eqvarIf => s [?|]. Qed.

End OptionRenamingType.

Global Instance obind_eqvar (T S : renamingType) : Equivariant (@obind T S).
Proof. by apply/eqvarIf2 => s f [x|] //=; rewrite rename_funE. Qed.

Global Instance oapp_eqvar (T S : renamingType) : Equivariant (@oapp T S).
Proof. by apply/eqvarIf3 => s f x [a|] //=; rewrite rename_funE. Qed.

Global Instance omap_eqvar (T S : renamingType) : Equivariant (@omap T S).
Proof. by apply/eqvarIf2 => s f [a|] //=; rewrite rename_funE. Qed.

Global Instance pmap_eqvar (T S : renamingType) : Equivariant (@pmap T S).
Proof.
by apply/eqvarIf2 => /= s f; elim=> [|x xs IH] //=; solve_rename_eq.
Qed.

#[hnf]
HB.instance Definition _ (T : renamingOrdType) :=
  Renaming.on (option T).

Section OptionNominalType.

Variable T : nominalType.
Implicit Types (x : option T) (a : T).

Lemma option_rename_nominalP x : exists N, finsupp x N.
Proof.
case: x=> [a|]; last by exists fset0.
apply: app_has_finsupp_eqv; exact: nominalP.
Qed.

#[hnf]
HB.instance Definition _ :=
  Renaming_isNominal.Build (option T) option_rename_nominalP.

End OptionNominalType.

#[hnf]
HB.instance Definition _ (T : nominalOrdType) :=
  Nominal.on (option T).

Section OptionDecNominalType.

Variable T : decNominalType.
Implicit Type x : option T.

Definition option_names x :=
  match x with
  | Some x => names x
  | None => fset0
  end.

Lemma option_renameP x : minsupp x (option_names x).
Proof.
case: x => [a|]; last exact: minsupp0.
apply: app_minsupp_eqv; [exact: Some_inj|exact: namesP].
Qed.

HB.instance Definition _ :=
  Nominal_isDecNominal.Build (option T) option_renameP.

End OptionDecNominalType.

#[hnf]
HB.instance Definition _ (T : decNominalOrdType) :=
  DecNominal.on (option T).

Section OptionTrivialNominalType.

Variable T : trivialNominalType.

Lemma option_renameT : forall s (x : option T), rename s x = x.
Proof. by move=> s [x|]; rewrite renameoE //= renameT. Qed.

HB.instance Definition _ :=
  DecNominal_isTrivial.Build (option T) option_renameT.

End OptionTrivialNominalType.

#[hnf]
HB.instance Definition _ (T : trivialNominalOrdType) :=
  TrivialNominal.on (option T).

Section FSetRenamingType.

Variable T : renamingOrdType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Type (X : {fset T}) (x y : T).

Definition fset_rename s X := rename s @: X.

Lemma fset_rename1 : RenamingProps.left_id fset_rename.
Proof.
rewrite /fset_rename => X.
rewrite -[RHS]imfset_id; apply/eq_imfset/rename1.
Qed.

Lemma fset_renameA : RenamingProps.associative fset_rename.
Proof.
rewrite /fset_rename.
by move=> ???; rewrite -imfset_comp /=; apply/eq_imfset/renameA.
Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (FSet.fset_type T) fset_rename1 fset_renameA.
#[hnf]
HB.instance Definition _ :=
  Renaming.copy {fset T} (FSet.fset_type T).

Lemma renamefsE s X : rename s X = rename s @: X.
Proof. by []. Qed.

Lemma eq_fsetR s X Y :
  (forall x, (x \in X) = (rename s x \in Y)) ->
  rename s X = Y.
Proof.
move=> e; apply/eq_fset=> x.
by rewrite (mem_imfset_can _ _ (renameK s) (renameKV s)) e renameKV.
Qed.

Global Instance fset0_eqvar : Equivariant (@fset0 T).
Proof. move=> s _; exact: imfset0. Qed.

Global Instance fset1_eqvar : Equivariant (@fset1 T).
Proof. by apply/eqvarIf => s x; rewrite -imfset1. Qed.

Global Instance fsetU_eqvar : Equivariant (@fsetU T).
Proof. by apply/eqvarIf2=> s X Y; rewrite -imfsetU. Qed.

Global Instance fsetI_eqvar : Equivariant (@fsetI T).
Proof.
apply/eqvarIf2=> s X Y; rewrite -imfsetI // => ????; exact: rename_inj.
Qed.

Global Instance fsetD_eqvar : Equivariant (@fsetD T).
Proof.
apply/eqvarIf2=> s X Y; apply/eq_fset=> x.
by rewrite !(mem_imfset_can _ _ (renameK s) (renameKV s), in_fsetD).
Qed.

Global Instance fsubset_eqvar : Equivariant (@fsubset T).
Proof.
apply/eqvarIf2 => s X Y.
apply/idP/idP; first exact: imfsetS.
rewrite -{2}(renameK s X) -{2}(renameK s Y); exact: imfsetS.
Qed.

Global Instance fdisjoint_eqvar : Equivariant (@fdisjoint T).
Proof. rewrite /fdisjoint; solve_equivariant. Qed.

Global Instance mem_fset_eqvar : Equivariant (@mem _ (fset_predType T)).
Proof.
apply/eqvarIf=> /= s X; apply/memER => /= x.
rewrite renamefsE mem_imfset_inj //; exact: @rename_inj.
Qed.

Global Instance fset_eqvar : Equivariant (@fset T).
Proof.
apply/eqvarIf=> /= s; elim=> //= [|x xs IH].
- rewrite -fset0E; solve_rename_eq.
- rewrite renamesE map_cons -renamesE !fset_cons; solve_rename_eq.
Qed.

End FSetRenamingType.

Global Instance imfset_eqvar {T S : decNominalOrdType} :
  Equivariant (@imfset T S).
Proof.
apply/eqvarIf2 => /= s f X.
rewrite !renamefsE -!imfset_comp; apply: eq_imfset => x.
by rewrite /= rename_funE.
Qed.

(* TODO: Find a better name/move? *)
Lemma minsupp_eqv (T : renamingType) (ns : T -> {fset name}) x :
  Equivariant ns ->
  finsupp x (ns x) ->
  minsupp x (ns x).
Proof.
move=> eqv_ns fs_x; apply: finsupp_lb2_minsupp => //.
move=> n1 n2 n1_x <-; set s : {fperm name} := fperm2 n1 n2.
have <- : rename s (ns x) = ns (rename s x) by solve_rename_eq.
by rewrite -[x in x \in _](fperm2L n1 n2); apply/imfsetP; exists n1.
Qed.

Section MoreFSet.

Variable T : decNominalType.
Implicit Types x : T.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Global Instance names_eqvar : Equivariant (@names T).
Proof.
have ns s x : names (rename s x) :<=: rename s (names x).
  apply/names_fsubsetP; apply: finsupp_rename; exact: finsupp_names.
apply/eqvarIf => s x; apply/eqP; rewrite eqEfsubset ns andbT.
rewrite -[X in fsubset _ X](imfsetK (renameKV s)) imfsetS //.
by rewrite -[in X in fsubset X _](renameK s x) ns.
Qed.

End MoreFSet.

(* MOVE *)

HB.factory Record CanIsNominal S of Renaming S := {
  T : nominalType;
  f : T -> S;
  g : S -> T;
  eqv_f : Equivariant f;
  gK : cancel g f;
}.

HB.builders Context S & CanIsNominal S.

Lemma cancel_nominalP (x : S) : exists N, finsupp x N.
Proof.
have [N NP] := nominalP (g x); exists N; rewrite -[x]gK.
apply: app_finsupp_eqv => //; exact: eqv_f.
Qed.

HB.instance Definition _ :=
  Renaming_isNominal.Build S cancel_nominalP.

HB.end.

Section FSetNominalOrdType.

Variable T : nominalOrdType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Type (X : {fset T}) (x y : T).

#[hnf]
HB.instance Definition _ :=
  CanIsNominal.Build (FSet.fset_type T) _ (@fsvalK T).
#[hnf]
HB.instance Definition _ :=
  Nominal.copy {fset T} (FSet.fset_type T).

End FSetNominalOrdType.

Section FSetDecNominalOrdType.
Variable T : decNominalOrdType.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Type (X : {fset T}) (x y : T).

Definition fset_names X := names (val X).

#[local]
Instance fset_names_eqvar : Equivariant fset_names.
Proof.
rewrite /fset_names; apply/eqvarIf=> /= s X.
have e1 x : (x \in X) = (rename s x \in rename s X).
  rewrite -[LHS](renameT s); solve_rename_eq.
have e2 n x : (n \in names x) = (rename s n \in names (rename s x)).
  rewrite -[LHS](renameT s); solve_rename_eq.
apply/eq_fsetR=> /= n; apply/(sameP idP)/(iffP idP); last first.
- case/bigcupP=> x x_X _ n_x; apply/bigcupP.
  by exists (rename s x); rewrite // -?e1 // -e2.
- case/bigcupP=> _ /imfsetP [x x_X ->] _ n_x; apply/bigcupP.
  by exists x; rewrite // e2.
Qed.

Lemma fset_names_minsupp X : minsupp X (fset_names X).
Proof.
apply: minsupp_eqv; last first.
move=> /= s s_X; rewrite -[in RHS](imfset_id X).
apply/eq_in_imfset=> x x_in.
suff s_x: supp s :#: names x by rewrite finsupp_names.
move: s_X; rewrite ![supp s :#: _]fdisjointC; apply: fdisjoint_trans.
exact: bigcup_sup.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (FSet.fset_type T) fset_names_minsupp.

#[hnf]
HB.instance Definition _ := DecNominal.copy {fset T} (FSet.fset_type T).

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

Lemma namesfs0 : names fset0 = fset0.
Proof. by rewrite namesfsE big_nil. Qed.

Lemma names_fset (xs : seq T) : names (fset xs) = names xs.
Proof.
apply/eqP; rewrite eqEfsubset; apply/andP; split; apply/fsubsetP.
  move=> n /namesfsP [x]; rewrite in_fset => x_xs n_x.
  by apply/namessP; eauto.
move=> n /namessP [x x_xs n_x].
by apply/namesfsP; exists x; rewrite ?in_fset.
Qed.

End FSetDecNominalOrdType.

Lemma namesfsnE (A : {fset name}) : names A = A.
Proof.
apply/eq_fset=> n; apply/namesfsP=> /=; have [inA|ninA] := boolP (n \in A).
  by exists n=> //; apply/namesnP.
by case=> [n' inA /namesnP nn']; move: ninA; rewrite nn' inA.
Qed.

Section FSetTrivialNominalOrdType.

Variable T : trivialNominalOrdType.

Let trivial_rename s (xs : {fset T}) : rename s xs = xs.
Proof.
by rewrite -[RHS]imfset_id renamefsE; apply/eq_imfset=> x; rewrite renameT.
Qed.

#[hnf]
HB.instance Definition _ :=
  DecNominal_isTrivial.Build (FSet.fset_type T) trivial_rename.
#[hnf]
HB.instance Definition _ :=
  TrivialNominal.copy {fset T} (FSet.fset_type T).

End FSetTrivialNominalOrdType.

Section FMapRenamingType.

Variables (T : renamingOrdType) (S : renamingType).

Implicit Type (m : {fmap T -> S}).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition fmap_rename s m :=
  mkfmapfp (fun x => rename s (m (rename s^-1 x)))
    (rename s (domm m)).

Lemma fmap_renameE s m x : fmap_rename s m x = rename s (m (rename s^-1 x)).
Proof.
rewrite mkfmapfpE (mem_imfset_can _ _ (renameK s) (renameKV s)) mem_domm.
by case: (m _).
Qed.

Lemma fmap_rename1 : RenamingProps.left_id fmap_rename.
Proof.
by move=> m; apply/eq_fmap=> x; rewrite fmap_renameE fperm1V !rename1.
Qed.

Lemma fmap_renameA : RenamingProps.associative fmap_rename.
Proof.
move=> s1 s2 m; apply/eq_fmap=> x.
by rewrite !fmap_renameE !renameA fperm_inv_mul.
Qed.

#[hnf]
HB.instance Definition _ :=
  hasRenaming.Build (FMap.fmap_type T S)
                    fmap_rename1 fmap_renameA.
#[hnf]
HB.instance Definition _ :=
  Renaming.copy {fmap T -> S} (FMap.fmap_type T S).

Lemma renamemE s m k : rename s m k = rename s (m (rename s^-1 k)).
Proof. exact: fmap_renameE. Qed.

Lemma eq_fmapR s m1 m2 :
  (forall x, rename s (m1 x) = m2 (rename s x)) ->
  rename s m1 = m2.
Proof.
by move=> e; apply/eq_fmap=> x; rewrite renamemE e renameKV.
Qed.

Global Instance getm_eqvar : Equivariant (@getm T S).
Proof. by apply/eqvarIf2 => /= s m x; rewrite renamemE renameK. Qed.

Global Instance setm_eqvar : Equivariant (@setm T S).
Proof.
apply/eqvarIf3=> /= s m x1 y; apply/eq_fmapR=> /= x2.
rewrite !setmE; solve_rename_eq.
Qed.

Global Instance remm_eqvar : Equivariant (@remm T S).
Proof.
apply/eqvarIf2=> /= s x1 y; apply/eq_fmapR=> x2.
rewrite !remmE; solve_rename_eq.
Qed.

Global Instance filterm_eqvar : Equivariant (@filterm T S).
Proof.
apply/eqvarIf2=> /= s f m; apply/eq_fmapR=> x.
by rewrite !filtermE; solve_rename_eq.
Qed.

Global Instance unionm_eqvar : Equivariant (@unionm T S).
Proof.
apply/eqvarIf2=> /= s m1 m2; apply/eq_fmapR=> x.
by rewrite !unionmE; solve_rename_eq.
Qed.

Global Instance emptym_eqvar : Equivariant (@emptym T S).
Proof. by apply/eqvarI=> s; apply/eq_fmapR. Qed.

Global Instance mkfmap_eqvar : Equivariant (@mkfmap T S).
Proof.
apply/eqvarIf=> s kvs; elim: kvs=> /= [|[k v] kvs IH] /=; solve_rename_eq.
Qed.

Global Instance mkfmapf_eqvar : Equivariant (@mkfmapf T S).
Proof.
apply/eqvarIf2=> /= s f X; apply/eq_fmapR=> x.
rewrite !mkfmapfE; solve_rename_eq.
Qed.

Global Instance mkfmapfp_eqvar : Equivariant (@mkfmapfp T S).
Proof.
apply/eqvarIf2=> /= s f X; apply/eq_fmapR=> x.
rewrite !mkfmapfpE; solve_rename_eq.
Qed.

Global Instance domm_eqvar : Equivariant (@domm T S).
Proof.
apply/eqvarIf=> /= s m; apply/eq_fsetR=> x.
rewrite !mem_domm -[LHS](renameT s); solve_rename_eq.
Qed.

End FMapRenamingType.

#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on (FMap.fmap_type T S).
#[hnf]
HB.instance Definition _ (T S : renamingOrdType) :=
  Renaming.on {fmap T -> S}.

Global Instance codomm_eqvar (T S : renamingOrdType) :
  Equivariant (@codomm T S).
Proof.
apply/eqvarIf=> /= s m; apply/eq_fsetR=> y.
apply/(sameP idP)/(iffP idP).
- case/codommP=> x; rewrite renamemE => m_x.
  apply/codommP; exists (rename s^-1 x)%fperm.
  by case: (m _) m_x => // y' [/rename_inj ->].
- case/codommP=> x m_x; apply/codommP; exists (rename s x).
  by rewrite renamemE renameK m_x.
Qed.

Section FMapNominalType.

Variables (T : nominalOrdType) (S : nominalType).

Implicit Types (m : {fmap T -> S}).

#[hnf]
HB.instance Definition _ :=
  CanIsNominal.Build (FMap.fmap_type T S) _ (@fmvalK T S).
#[hnf]
HB.instance Definition _ :=
  Nominal.copy {fmap T -> S} (FMap.fmap_type T S).

End FMapNominalType.

#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on (FMap.fmap_type T S).
#[hnf]
HB.instance Definition _ (T S : nominalOrdType) :=
  Nominal.on {fmap T -> S}.

Section FMapDecNominalOrdType.

Variables (T S : decNominalOrdType).

Implicit Types (m : {fmap T -> S}) (x : T) (y : S).

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition fmap_names m :=
  names (domm m) :|: names (codomm m).

Local Instance fmap_names_eqvar : Equivariant fmap_names.
Proof. rewrite /fmap_names; solve_equivariant. Qed.

Lemma fmap_namesP m : minsupp m (fmap_names m).
Proof.
apply/minsupp_eqv=> s; rewrite fdisjointUr; case/andP=> s_dom s_codom.
have mem_dommR x : (x \in domm m) = (rename s x \in domm m).
  rewrite -[in RHS](finsupp_names s_dom) -[LHS](renameT s).
  solve_rename_eq.
have mem_codommR y : (y \in codomm m) = (rename s y \in codomm m).
  rewrite -[in RHS](finsupp_names s_codom) -[LHS](renameT s).
  solve_rename_eq.
apply/eq_fmapR=> x; case eqv: (m x) => [y|] /=; last first.
  by symmetry; apply/dommPn; rewrite -mem_dommR mem_domm eqv.
have -> : rename s x = x.
  apply: finsupp_names; move: s_dom; rewrite ![supp s :#: _]fdisjointC.
  by apply: fdisjoint_trans; apply: bigcup_sup; rewrite // mem_domm eqv.
rewrite eqv; suff ey: rename s y = y by rewrite -[in RHS]ey.
apply: finsupp_names; move: s_codom; rewrite ![supp s :#: _]fdisjointC.
by apply: fdisjoint_trans; apply: bigcup_sup => //; apply/codommP; exists x.
Qed.

#[hnf]
HB.instance Definition _ :=
  Nominal_isDecNominal.Build (FMap.fmap_type T S) fmap_namesP.
#[hnf]
HB.instance Definition _ :=
  DecNominal.copy {fmap T -> S} (FMap.fmap_type T S).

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

Lemma names_unionm_sub m1 m2 :
  names (unionm m1 m2) :<=: names m1 :|: names m2.
Proof.
apply/names_fsubsetP; apply: app_finsupp2_eqv; exact: finsupp_names.
Qed.

Lemma namesm_unionl m1 m2 : fsubset (names m1) (names (unionm m1 m2)).
Proof.
apply/fsubsetP=> n; case/namesmP=> [k v|k v] get_k Pn;
apply/namesmP; have get_k' : unionm m1 m2 k = Some v by rewrite unionmE get_k.
  by eapply PMFreeNamesKey; eauto.
by eapply PMFreeNamesVal; eauto.
Qed.

Lemma namesm_union_disjoint m1 m2 :
  domm m1 :#: domm m2 ->
  names (unionm m1 m2) = names m1 :|: names m2.
Proof.
move=> dis; apply/eqP; rewrite eqEfsubset fsubUset.
rewrite [in names m2 :<=: _]unionmC // !namesm_unionl !andbT.
by rewrite names_unionm_sub.
Qed.

Lemma namesm_filter p m : names (filterm p m) :<=: names m.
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

End FMapDecNominalOrdType.

Lemma const_fun_finsuppE {T : renamingType} (x : T) N :
  finsupp (fun _ : unit => x) N ->
  finsupp x N.
Proof.
move=> fs s dis; move/(_ s dis) in fs.
by rewrite -[x]/((fun=> x) tt) -rename_funE fs.
Qed.

Lemma const_fun_finsuppI {T S : renamingType} (x : S) N :
  finsupp x N ->
  finsupp (fun _ : T => x) N.
Proof.
by move=> fs s dis; apply/funER => _; rewrite fs.
Qed.

Lemma curry_finsupp {T S R : renamingType} (f : T -> S -> R) N :
  finsupp (fun p => f p.1 p.2) N ->
  finsupp f N.
Proof.
move=> fs s dis; apply/funER=> x; apply/funER=> y.
by rewrite -[f x y]/((fun p => f p.1 p.2) (x, y)) -rename_funE fs.
Qed.

Lemma app_finsupp' {T S R : renamingType} (f : T -> S -> R) (g : T -> S) N :
  finsupp (fun x => f x) N ->
  finsupp g N ->
  finsupp (fun x => f x (g x)) N.
Proof.
move=> fs_f fs_g s dis; apply/funER=> x.
by rewrite -!rename_funE fs_f // fs_g //.
Qed.

Lemma id_finsupp {T : renamingType} N : finsupp (fun x : T => x) N.
Proof. by move=> s _; apply/funER. Qed.

Lemma eqvar_finsupp {T S : renamingType} (x : S) N :
  Equivariant x ->
  finsupp (fun _ : T => x) N.
Proof.
move=> eqv_x; apply: const_fun_finsuppI.
by apply: finsuppS eqv_x; rewrite fsub0set.
Qed.

Ltac ensure_fun :=
  lazymatch goal with
  | [ |- finsupp (fun _ : _ => _) _ ] => idtac
  | [ |- finsupp _ _ ] => apply: const_fun_finsuppE
  end.

Ltac solve_finsupp' :=
  ensure_fun;
  repeat (simpl; lazymatch goal with
  | [ H : finsupp ?x ?N |- finsupp (fun _ => ?x) ?N ] =>
      exact (const_fun_finsuppI H)
  | [ |- finsupp (fun x => x) ?N ] => apply id_finsupp
  | [ |- finsupp (fun x y => _) ?N ] => apply curry_finsupp
  | [ |- finsupp (fun _ : ?T => ?X) ?N ] => apply (eqvar_finsupp _)
  | [ |- finsupp (fun x : ?T => ?F ?X) ?N ] =>
    let F := constr:(fun x : T => F) in
    let X := constr:(fun x : T => X) in
    apply (@app_finsupp' _ _ _ F X N)
  end).

Ltac solve_equivariant' :=
  match goal with
  | [ |- Equivariant ?x ] => rewrite /Equivariant; solve_finsupp'
  end.

Global Instance app_eqvar {T S : renamingType} (f : T -> S) (x : T) :
  Equivariant f ->
  Equivariant x ->
  Equivariant (f x).
Proof. apply: app_finsupp_eqv. Qed.

Section MoreFmap.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Implicit Types T S R : decNominalOrdType.

Global Instance fmap_of_seq_eqvar T : Equivariant (@fmap_of_seq T).
Proof.
apply/eqvarIf=> /= s xs; apply/eq_fmapR => /= n.
rewrite !fmap_of_seqE; by solve_rename_eq.
Qed.

Global Instance uncurrym_eqvar T S R : Equivariant (@uncurrym T S R).
Proof.
apply/eqvarIf=> /= s m; apply/eq_fmapR=> /= p.
by rewrite !uncurrymE; solve_rename_eq.
Qed.

Global Instance currym_eqvar T S R : Equivariant (@currym T S R).
Proof. rewrite /currym; solve_equivariant'. Qed.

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
