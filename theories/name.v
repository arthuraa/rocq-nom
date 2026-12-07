From HB Require Import structures.

From mathcomp Require Import
  ssreflect ssrfun ssrbool ssrnat eqtype seq choice fintype.

From deriving Require Import deriving.

From extructures Require Import ord fset fmap ffun fperm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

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
    n |` freshk k' (n |` ns)
  else fset0.

Lemma freshkP k ns : freshk k ns `#` ns.
Proof.
elim: k ns => [|k IH] ns /=; first exact: fdisjoint0s.
apply/fdisjointP=> n /fset1UP [->|]; first exact: freshP.
move: n; apply/fdisjointP; rewrite fdisjoint_sym.
apply/(fdisjointSl (fsubsetUr (fset1 (fresh ns)) ns)).
by rewrite fdisjoint_sym.
Qed.

Lemma size_freshk k ns : size (freshk k ns) = k.
Proof.
elim: k ns=> [//|k IH] ns.
rewrite (lock val) /= -lock sizesU1 IH -add1n; congr addn.
move: (fresh _) (freshP ns)=> n Pn.
move: (freshkP k (n |` ns)); rewrite fdisjoint_sym=> /fdisjointP/(_ n).
by rewrite in_fset1U eqxx /= => /(_ erefl) ->.
Qed.

End Fresh.

Module Type AvoidSig.
Local Open Scope fset_scope.
Parameter avoid : {fset name} -> {fset name} -> {fperm name}.
Axiom avoidP : forall D A, (avoid D A @` A) `#` D.
Axiom supp_avoid : forall D A, finsupp (avoid D A) `#` (A `\` D).
End AvoidSig.

Module Export AvoidDef : AvoidSig.

Local Open Scope fset_scope.
Local Open Scope fperm_scope.

Definition avoid D A :=
  let ns_old := A `&` D in
  let ns_new := freshk (size ns_old) (A `|` D) in
  let ss := fperm_on (ns_old `|` ns_new) in
  let s_ok (s : {fperm name}) := s @` ns_old == ns_new in
  odflt 1 (fpick s_ok ss).

Lemma avoidP D A : (avoid D A @` A) `#` D.
Proof.
rewrite /avoid.
move: (size_freshk (size (A `&` D)) (A `|` D)).
move: (freshkP (size (A `&` D)) (A `|` D)).
move: (freshk _ _)=> N dis Psize.
case: fpickP=> [s /eqP Ps|] //=.
  rewrite -in_fperm_on -{2}(fsetID A D) imfsetU Ps=> sub.
  rewrite fdisjoint_sym; apply/fdisjointP=> n n_in_D.
  move: (dis); rewrite in_fsetU negb_or fdisjoint_sym.
  move/fdisjointP/(_ n); rewrite in_fsetU n_in_D orbT=> /(_ erefl) nN //=.
  rewrite nN /= (_ : s @` (A `\` D) = A `\` D) ?in_fsetD ?n_in_D //.
  rewrite -[RHS]imfset_id; apply/eq_in_imfset=> {n_in_D nN} n.
  rewrite in_fsetD=> /andP [nD nA]; apply/finsuppPn.
  move/fsubsetP/(_ n)/contra: sub; apply.
  rewrite in_fsetU in_fsetI nA (negbTE nD) /=.
  move: dis; rewrite fdisjoint_sym=> /fdisjointP/(_ n).
  by rewrite in_fsetU nA=> /(_ erefl).
move: Psize => /esym Psize P.
have [s sub im_s] := find_fperm Psize.
by rewrite in_fperm_on in sub; move: (P s sub); rewrite im_s eqxx.
Qed.

Lemma supp_avoid D A : finsupp (avoid D A) `#` (A `\` D).
Proof.
rewrite /avoid.
move: (size_freshk (size (A `&` D)) (A `|` D)).
move: (freshkP (size (A `&` D)) (A `|` D)).
move: (freshk _ _)=> N dis Psize.
case: fpickP=> [s /eqP Ps|] //=.
  rewrite -in_fperm_on=> /fsubsetP sub.
  apply/fdisjointP=> n; apply: contraTN; rewrite in_fsetD=> /andP [nD nA].
  move/(_ n)/contra: sub; apply.
  rewrite in_fsetU negb_or in_fsetI (negbTE nD) andbF /=.
  move: dis; rewrite fdisjoint_sym=> /fdisjointP/(_ n); apply.
  by rewrite in_fsetU nA.
move: Psize => /esym Psize P.
have [s sub im_s] := find_fperm Psize.
by rewrite in_fperm_on in sub; move: (P s sub); rewrite im_s eqxx.
Qed.

End AvoidDef.
