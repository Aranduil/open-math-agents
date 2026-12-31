import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R2

/-! The one-vertex extension of the orthogonal polarity graph, expressed in affine coordinates.
The critical-order obstruction is discussed by He, Ma and Yang (arXiv:1912.00986) and in the parent reduction.
Here the explicit count and the unique, non-induced square are proved over every finite field. -/
-- Credit: @ordinarybob
namespace OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H2_R1
namespace Polarity

section
open SimpleGraph
private inductive Pt (K : Type*) where
| aff (x y : K)
| line (x : K)
| top
deriving DecidableEq, Fintype

variable {K : Type*} [Field K]
private def inc : Pt K → Pt K → Prop
  | .aff x y,.aff u v => y+v=x*u
  | .aff x _,.line u => x=u
  | .line u,.aff x _ => x=u
  | .line _,.top | .top,.line _ | .top,.top => True
  | _,_ => False

private lemma aff_unique {x y u v z w t s : K}
    (h : x ≠ u ∨ y ≠ v) (h1 : y+w=x*z) (h2 : v+w=u*z)
    (h3 : y+s=x*t) (h4 : v+s=u*t) : z=t ∧ w=s := by
  have hx : x≠u := by rintro rfl;apply h.resolve_left (by simp);linear_combination h1-h2
  have hz : (x-u)*(z-t)=0 := by linear_combination -h1+h2+h3-h4
  have e : z=t := sub_eq_zero.mp <| (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hx)
  subst t
  exact ⟨rfl, by linear_combination h1-h3⟩

lemma inc_symm (a b : Pt K) : inc a b ↔ inc b a := by
  cases a <;> cases b <;> simp [inc,add_comm,mul_comm]

lemma inc_unique {a c b d : Pt K} (ac : a≠c)
    (ab : inc a b) (cb : inc c b) (ad : inc a d) (cd : inc c d) : b=d := by
  cases a <;> cases c <;> cases b <;> cases d <;> simp only [inc,Pt.aff.injEq,Pt.line.injEq,reduceCtorEq] at * <;> try contradiction
  all_goals first | (apply aff_unique <;> grind) | grind

private def old (a b : Pt K) := a≠b ∧ inc a b
private def touch (a : Pt K) := a=.top ∨ a=.line 0 ∨ a=.aff 0 0

private def graph : SimpleGraph (Option (Pt K)) where
  Adj
    | some a,some b => old a b
    | some a,none | none,some a => touch a
    | none,none => False
  symm := ⟨by rintro (_|a) (_|b) <;> simp [old,ne_comm,inc_symm]⟩
  loopless := ⟨by rintro (_|a) <;> simp [old]⟩

lemma touch_pair {a b m : Pt K} (ne : a ≠ b)
    (ta : touch a) (tb : touch b) (am : old a m) (bm : old b m) :
    (a=.top ∧ b=.aff 0 0 ∨ b=.top ∧ a=.aff 0 0) ∧ m=.line 0 := by
  rcases ta with rfl|rfl|rfl <;> rcases tb with rfl|rfl|rfl <;> cases m <;> simp only [old,inc,Pt.aff.injEq,Pt.line.injEq,reduceCtorEq] at * <;> grind
end

section
open SimpleGraph
variable {K : Type*} [Field K]

lemma old_symm {a b : Pt K} (h : old a b) : old b a := ⟨Ne.symm h.1,(inc_symm _ _).mp h.2⟩

private def opp (a c : Option (Pt K)) :=
  (a=some .top ∧ c=some (.aff 0 0)) ∨ (c=some .top ∧ a=some (.aff 0 0)) ∨
  (a=none ∧ c=some (.line 0)) ∨ (c=none ∧ a=some (.line 0))

lemma opposite {a c b d : Option (Pt K)} (ac : a ≠ c) (bd : b ≠ d)
    (ab : graph.Adj a b) (cb : graph.Adj c b) (ad : graph.Adj a d) (cd : graph.Adj c d) :
    opp a c := by
  cases a <;> cases c <;> cases b <;> cases d <;>
    simp only [graph,ne_eq,Option.some.injEq,reduceCtorEq,not_false_eq_true] at * <;> try contradiction
  case none.some.some.some =>
    obtain ⟨_,rfl⟩:=touch_pair bd ab ad (old_symm cb) (old_symm cd)
    simp [opp]
  case some.none.some.some =>
    obtain ⟨_,rfl⟩:=touch_pair bd cb cd (old_symm ab) (old_symm ad)
    simp [opp]
  case some.some.none.some =>
    obtain ⟨h,_⟩:=touch_pair ac ab cb ad cd
    simpa [opp] using h
  case some.some.some.none =>
    obtain ⟨h,_⟩:=touch_pair ac ad cd ab cb
    simpa [opp] using h
  case some.some.some.some =>
    exact (bd (inc_unique ac ab.2 cb.2 ad.2 cd.2)).elim

private def C:=cycleGraph 4
private instance : DecidableRel C.Adj := inferInstanceAs (DecidableRel (cycleGraph 4).Adj)
private def seq : Fin 4 → Option (Pt K) := ![some .top,none,some (.aff 0 0),some (.line 0)]
private def idx : Option (Pt K) → Fin 4
  | some .top => 0 | none => 1 | some (.aff _ _) => 2 | some (.line _) => 3

private def standard : C.Copy (graph (K:=K)) where
  toHom := ⟨seq,by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | (exfalso;exact (by decide : ¬ C.Adj _ _) hij)
            | simp [seq,graph,old,touch,inc]⟩
  injective' := by
    intro i j hh;fin_cases i <;> fin_cases j <;> simp [seq] at *

private lemma opposite_of_copy (f : C.Copy (graph (K:=K))) {a b c d : Fin 4}
    (hac : a ≠ c) (hbd : b ≠ d) (ab : C.Adj a b) (cb : C.Adj c b)
    (ad : C.Adj a d) (cd : C.Adj c d) : opp (f a) (f c) :=
  opposite (f.injective.ne hac) (f.injective.ne hbd) (f.toHom.map_rel ab)
    (f.toHom.map_rel cb) (f.toHom.map_rel ad) (f.toHom.map_rel cd)

private lemma tab {a c : Option (Pt K)} (h : opp a c) :
    seq (idx a)=a ∧ seq (idx c)=c ∧ idx a+2=idx c := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem unique_image (f : C.Copy (graph (K:=K))) : f.toSubgraph = (standard (K:=K)).toSubgraph := by
  have h0 : opp (f 0) (f 2) := opposite_of_copy (b:=1) (d:=3) f (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : opp (f 1) (f 3) := opposite_of_copy (b:=0) (d:=2) f (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let h : Fin 4 → Fin 4 := fun i => idx (f i)
  have hf : ∀ i, seq (h i) = f i := by
    intro i;fin_cases i
    · exact (tab h0).1
    · exact (tab h1).1
    · exact (tab h0).2.1
    · exact (tab h1).2.1
  have hi : Function.Injective h := fun i j he => f.injective ((hf i).symm.trans ((congrArg seq he).trans (hf j)))
  have check : ∀ p : Fin 4 → Fin 4, Function.Injective p → p 0+2=p 2 → p 1+2=p 3 →
      ∀ i j, C.Adj (p i) (p j) ↔ C.Adj i j := by decide
  let e : C ≃g C := ⟨Equiv.ofBijective h ⟨hi,Finite.surjective_of_injective hi⟩,
    by exact check h hi (tab h0).2.2 (tab h1).2.2 _ _⟩
  have fe : f = standard.comp e.toCopy := Copy.ext (fun i => (hf i).symm)
  rw [fe]
  change Subgraph.map (standard.toHom.comp e.toHom) ⊤ = _
  rw [Subgraph.map_comp,Subgraph.map_iso_top]

theorem one_copy [Fintype K] : {H : (graph (K:=K)).Subgraph | Nonempty (H.coe ≃g cycleGraph 4)}.ncard = 1 := by
  have eq : {H : (graph (K:=K)).Subgraph | Nonempty (H.coe ≃g cycleGraph 4)} = {standard.toSubgraph} := by
    ext H
    constructor
    · rintro ⟨e⟩
      have hm : H ∈ Set.range (Copy.toSubgraph (A:=C)) := by
        rw [Copy.range_toSubgraph];exact ⟨e.symm⟩
      obtain ⟨f,rfl⟩:=hm
      exact unique_image f
    · rintro rfl;exact ⟨standard.isoToSubgraph.symm⟩
  rw [eq,Set.ncard_singleton]
end

section
open Finset SimpleGraph
variable {K : Type*} [Field K] [Fintype K]
private noncomputable def bit (P : Prop) : ℕ := @ite _ P (Classical.propDecidable _) 1 0

private def pointsEquiv : (K × K ⊕ (K ⊕ Unit)) ≃ Pt K where
  toFun | .inl (x,y) => .aff x y | .inr (.inl x) => .line x | .inr (.inr _) => .top
  invFun | .aff x y => .inl (x,y) | .line x => .inr (.inl x) | .top => .inr (.inr ())
  left_inv := by rintro (⟨x,y⟩|x|⟨⟩) <;> rfl
  right_inv := by rintro (⟨_,_⟩|⟨_⟩|⟨⟩) <;> rfl

lemma card_points : Fintype.card (Pt K)=Fintype.card K^2+Fintype.card K+1 := by
  rw [←Fintype.card_congr (pointsEquiv (K:=K))]
  simp [pow_two, Nat.add_assoc]

lemma sum_points (f : Pt K → ℕ) : ∑ a,f a =
    (∑ x : K,∑ y : K,f (.aff x y))+(∑ x : K,f (.line x))+f .top := by
  rw [←Equiv.sum_comp (pointsEquiv (K:=K)) f,Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp [pointsEquiv,add_assoc]

private lemma delta (x : K) : (∑ y : K,bit (y=x))=1 := by classical simp [bit]
private lemma delta' (x : K) : (∑ y : K,bit (x=y))=1 := by classical simp [bit]

lemma incidence_row (a : Pt K) : (∑ b : Pt K, bit (inc a b))=Fintype.card K+1 := by
  classical
  rw [sum_points]
  cases a with
  | aff x y =>
    have eq (u w : K) : y+w=x*u ↔ w=x*u-y := by constructor <;> intro e <;> linear_combination e
    simp only [inc,eq,delta,delta']
    simp [bit]
  | line x =>
    simp only [inc]
    rw [Finset.sum_comm]
    simp only [delta]
    simp [bit]
  | top =>
    simp [inc,bit]

lemma loop_sum : (∑ a : Pt K,bit (inc a a))=Fintype.card K+1 := by
  classical
  rw [sum_points]
  simp only [inc]
  by_cases char2 : (2:K)=0
  · have eq (x y : K) : y+y=x*x ↔ x=0 := by
      rw [←two_mul,char2,zero_mul,eq_comm,mul_eq_zero];simp
    simp_rw [eq]
    rw [Finset.sum_comm]
    simp only [delta]
    simp [bit]
  · have eq (x y : K) : y+y=x*x ↔ y=x*x/2 := by
      rw [eq_div_iff char2,mul_two]
    simp_rw [eq,delta]
    simp [bit]

lemma touch_sum : (∑ a : Pt K,bit (touch a))=3 := by
  classical
  rw [sum_points]
  have row (x : K) : (∑ y : K,bit (touch (.aff x y)))=bit (x=0) := by
    by_cases h : x=0 <;> simp [touch,bit,h]
  simp_rw [row]
  simp [touch,bit]

lemma old_row (a : Pt K) : (∑ b : Pt K,bit (old a b))+bit (inc a a)=Fintype.card K+1 := by
  classical
  have eq (b : Pt K) : bit (old a b)+bit (a=b ∧ inc a a)=bit (inc a b) := by
    by_cases h : a=b
    · subst b;simp [bit,old]
    · simp [bit,old,h]
  have diag : (∑ b : Pt K,bit (a=b ∧ inc a a))=bit (inc a a) := by
    by_cases h : inc a a <;> simp [bit,h]
  rw [←diag,←sum_add_distrib]
  simpa only [eq] using incidence_row (K:=K) a

private noncomputable instance graphDec : DecidableRel (graph (K:=K)).Adj := Classical.decRel _

lemma degree_sum_repr (v : Option (Pt K)) : (graph (K:=K)).degree v=∑ w,bit (graph.Adj v w) := by
  classical
  rw [←card_neighborFinset_eq_degree,neighborFinset_eq_filter]
  simp [bit]

lemma edge_count : 2*(graph (K:=K)).edgeFinset.card=Fintype.card K*(Fintype.card K+1)^2+6 := by
  classical
  let q:=Fintype.card K
  have newdeg : (graph (K:=K)).degree none=3 := by
    rw [degree_sum_repr,Fintype.sum_option]
    change bit False+(∑ a : Pt K,bit (touch a))=3
    rw [touch_sum];simp [bit]
  have base (a : Pt K) : graph.degree (some a)+bit (inc a a)=q+1+bit (touch a) := by
    rw [degree_sum_repr,Fintype.sum_option]
    change bit (touch a)+(∑ b : Pt K,bit (old a b))+bit (inc a a)=_
    have :=old_row a; dsimp only [q];omega
  have h:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun a _ => base a)
  simp only [sum_add_distrib,loop_sum,touch_sum,sum_const,card_univ,nsmul_eq_mul,card_points] at h
  have hh:= (graph (K:=K)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_option,newdeg] at hh
  dsimp only [q] at h
  nlinarith only [h,hh]
end

section
open SimpleGraph Finset Filter

private lemma mapped_image {V W U : Type*} {A : SimpleGraph V} {B : SimpleGraph W} {D : SimpleGraph U}
    (e : B ≃g D) (f : A.Copy B) :
    (e.toCopy.comp f).toSubgraph=Subgraph.map e.toHom f.toSubgraph := by
  change Subgraph.map (e.toHom.comp f.toHom) ⊤=_
  rw [Subgraph.map_comp]

lemma one_iso {K V : Type*} [Field K] {D : SimpleGraph V} (e : graph (K:=K) ≃g D) :
    {S : D.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard=1 := by
  let st:=e.toCopy.comp (standard (K:=K))
  have uq (f : C.Copy D) : f.toSubgraph=st.toSubgraph := by
    have id : e.toCopy.comp (e.symm.toCopy.comp f)=f := Copy.ext (fun i => e.apply_symm_apply (f i))
    rw [←id,mapped_image,unique_image]
    exact (mapped_image e standard).symm
  have eq : {S : D.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}={st.toSubgraph} := by
    ext S;constructor
    · rintro ⟨iso⟩
      have hm : S ∈ Set.range (Copy.toSubgraph (A:=C)) := by rw [Copy.range_toSubgraph];exact ⟨iso.symm⟩
      obtain ⟨f,rfl⟩:=hm;exact uq f
    · rintro rfl;exact ⟨st.isoToSubgraph.symm⟩
  rw [eq,Set.ncard_singleton]

theorem prime_power_witness (p k : ℕ) (hp : p.Prime) (hk : k ≠ 0) :
    let q:=p^k
    ∃ G : SimpleGraph (Fin (q^2+q+2)),
      2*G.edgeSet.ncard=q*(q+1)^2+6 ∧
      {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard=1 := by
  classical
  letI : Fact p.Prime:=⟨hp⟩
  let K:=GaloisField p k
  letI : Fintype K:=Fintype.ofFinite K
  have q : Fintype.card K=p^k := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p k hk
  have card : Fintype.card (Option (Pt K))=(p^k)^2+p^k+2 := by rw [Fintype.card_option,card_points,q]
  let e:=Fintype.equivFinOfCardEq card
  let G:=(graph (K:=K)).map e.toEmbedding
  let iso : graph (K:=K) ≃g G := Iso.map e graph
  refine ⟨G,?_,one_iso iso⟩
  have edge:=edge_count (K:=K)
  rw [q,iso.card_edgeFinset_eq] at edge
  simpa only [Set.ncard_eq_toFinset_card',edgeFinset] using edge

private lemma ncard_filter {α : Type*} [Fintype α] (P Q : α → Prop) [DecidablePred Q]
    (h : ∀ a,P a ↔ Q a) : {a | P a}.ncard=(Finset.univ.filter Q).card := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  apply congrArg Finset.card;ext a
  simpa only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter_univ] using h a

private lemma cycleCount {V W : Type*} [Fintype V] (G : SimpleGraph V) (H : SimpleGraph W) :
    {S : G.Subgraph | Nonempty (S.coe ≃g H)}.ncard=G.copyCount H := by
  classical
  unfold SimpleGraph.copyCount
  exact ncard_filter _ _ (fun _ => ⟨fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ => ⟨e.symm⟩⟩)

private lemma edgeCount {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeSet.ncard=G.edgeFinset.card := Set.ncard_eq_toFinset_card' _

set_option maxHeartbeats 900000 in
/-- Deleting at most one edge per copy gives an unconditional extremal lower bound. -/
lemma one_above {n : ℕ} (G : SimpleGraph (Fin n))
    (h : {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard=1) :
    G.edgeSet.ncard ≤ extremalNumber n (cycleGraph 4)+1 := by
  classical
  rw [cycleCount] at h
  have nonemptyCycle : cycleGraph 4 ≠ ⊥ := by
    intro h
    have adj : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at adj;exact adj
  have upper:=card_edgeFinset_le_extremalNumber (free_killCopies (G:=G) nonemptyCycle)
  have lower:=le_card_edgeFinset_killCopies (G:=G) (H:=cycleGraph 4)
  rw [←edgeCount,Fintype.card_fin] at upper
  rw [←edgeCount,←edgeCount] at lower
  omega
end

end Polarity

open SimpleGraph Filter

/-- Does the extremal number eventually avoid the He–Ma–Yang conjectured value
q(q+1)^2/2 + 2 at the orders q^2+q+2? Equality produces an explicit counterexample. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
  q.isPowerOfTwo → n=q^2+q+2 →
  2*extremalNumber n (cycleGraph 4) ≠ q*(q+1)^2+4

/-- In the remaining range the graph has at least q(q+1)^2/2 + 4 edges. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
  q.isPowerOfTwo → n=q^2+q+2 →
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.edgeFinset.card=extremalNumber n (cycleGraph 4)+1 →
    q*(q+1)^2+8 ≤ 2*G.edgeFinset.card →
    {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard≠1

private lemma witness_at {n q : ℕ} (hn : 5 ≤ n) (hq : q.isPowerOfTwo) (eq : n=q^2+q+2) :
    ∃ G : SimpleGraph (Fin n), 2*G.edgeSet.ncard=q*(q+1)^2+6 ∧
      {S : G.Subgraph | Nonempty (S.coe ≃g cycleGraph 4)}.ncard=1 := by
  rcases hq with ⟨k,rfl⟩
  have hk : k ≠ 0 := by intro hz;subst k;norm_num at eq;omega
  subst n;exact Polarity.prime_power_witness 2 k (by decide) hk

/-- The first subproblem is necessary for the parent statement. -/
theorem necessary : OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H2 → H1 := by
  classical
  intro h
  filter_upwards [h,eventually_ge_atTop 5] with n good hn
  intro q hq eq bad
  obtain ⟨G,edges,one⟩:=witness_at hn hq eq
  have hc : G.edgeSet.ncard=G.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  exact good ⟨q,hq,eq⟩ G (by omega) one

theorem main : H1 → H2 → OMA.R_Erdos60_erdos_60_variants_two_copies_R2.H2 := by
  classical
  intro h1 h2
  filter_upwards [h1,h2,eventually_ge_atTop 5] with n exclude higher hn
  rintro ⟨q,hq,eq⟩ G _ edge
  obtain ⟨W,edges,one⟩:=witness_at hn hq eq
  have bound:=Polarity.one_above W one
  have avoid:=exclude q hq eq
  exact higher q hq eq G edge (by omega)

end OMA.R_Erdos60_erdos_60_variants_two_copies_R2_H2_R1
