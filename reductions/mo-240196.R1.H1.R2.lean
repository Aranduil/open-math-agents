import OMAReductions.R_mo_240196_R1
import Mathlib

/-!
# Disjoint unique representations and the arithmetic removal lemma

Reduction mo-240196.R1.H1.R2 of step mo-240196.R1.H1
Credit: @Aranduil. Source: Dominic van der Zypen, MathOverflow 240196.
The tripartite construction follows the Ruzsa–Szemerédi argument in
Mathlib.Combinatorics.Extremal.RuzsaSzemeredi and the counting approach
of Mathlib.Combinatorics.Additive.Corner.Roth.

The two sufficient conjectures bound the arithmetic means of d log(d+1)
for left and right endpoint degrees in the unique-sum graph, normalized
by the dyadic window. We prove that a vanishing fraction of parents meets
every new pair. Split the degrees there at a fixed threshold, then let the
threshold grow. This handles both same-age and mixed-age pairs together.
The parent reduction is due to @UlteriorAI.
-/

open Finset SimpleGraph TripartiteFromTriangles OMA.S_mo_240196
open scoped Classical
noncomputable section
namespace OMA.R_mo_240196_R1_H1_R2


/- Small tricolored matchings over bounded intervals.
The same numerical bound works simultaneously for every matching. -/
set_option maxHeartbeats 1400000 in
lemma matching (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ (I : Type) [Fintype I] (a b : I → ℕ),
      (∀ i, a i < n) → (∀ i, b i < n) →
      (∀ i j k, a i + b j = a k + b k → i = k ∧ j = k) →
      (Fintype.card I : ℝ) < δ * n := by
  let c := triangleRemovalBound (δ/36)
  have hc : 0 < c := triangleRemovalBound_pos (by positivity)
  obtain ⟨B,hB⟩ := exists_nat_gt (1/c)
  refine ⟨B,?_⟩
  intro n hn I _ a b ha hb unique
  have large : 1 < c*n := by
    have := (div_lt_iff₀ hc).mp (hB.trans_le (by exact_mod_cast hn : (B : ℝ) ≤ n))
    rwa [mul_comm] at this
  have pos : 0 < (n : ℝ) := by by_contra! h; nlinarith
  let f : (Fin n × I) ↪ Fin n × Fin (2*n) × Fin (3*n) :=
    ⟨fun z => (z.1, ⟨z.1.val+a z.2,by have := ha z.2;omega⟩,
      ⟨z.1.val+a z.2+b z.2,by have := ha z.2; have := hb z.2;omega⟩), by
      rintro ⟨x,i⟩ ⟨y,j⟩ he
      simp only [Prod.mk.injEq,Fin.mk.injEq] at he
      obtain ⟨rfl,h,_⟩ := he
      have e := (unique i j j (by omega)).1
      rw [e]⟩
  let t := univ.map f
  have mem (x : Fin n) (y : Fin (2*n)) (z : Fin (3*n)) :
      (x,y,z) ∈ t ↔ ∃ i, y.val = x.val+a i ∧ z.val = x.val+a i+b i := by
    constructor
    · intro h
      obtain ⟨⟨w,i⟩,_,he⟩ := mem_map.mp h
      have e := Prod.mk.inj he
      have hw : w = x := e.1
      subst w
      obtain ⟨h1,h2⟩ := Prod.mk.inj e.2
      exact ⟨i,congrArg Fin.val h1.symm,congrArg Fin.val h2.symm⟩
    rintro ⟨i,h1,h2⟩
    exact mem_map.mpr ⟨(x,i),mem_univ _,Prod.ext rfl (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm))⟩
  let _ : ExplicitDisjoint t := by
    constructor
    · intro x y z w h h'
      obtain ⟨i,hi,hi'⟩ := (mem _ _ _).mp h
      obtain ⟨j,hj,hj'⟩ := (mem _ _ _).mp h'
      have e := (unique i j i (by omega)).2
      subst j
      exact Fin.ext (by omega)
    · intro x y z w h h'
      obtain ⟨i,hi,hi'⟩ := (mem _ _ _).mp h
      obtain ⟨j,hj,hj'⟩ := (mem _ _ _).mp h'
      have e := (unique i i j (by omega)).1
      subst j
      exact Fin.ext (by omega)
    intro x y z w h h'
    obtain ⟨i,hi,hi'⟩ := (mem _ _ _).mp h
    obtain ⟨j,hj,hj'⟩ := (mem _ _ _).mp h'
    have e := (unique i j j (by omega)).1
    subst j
    exact Fin.ext (by omega)
  let _ : NoAccidental t := by
    constructor
    intro x x' y y' z z' h₁ h₂ h₃
    obtain ⟨i,hi,hi'⟩ := (mem _ _ _).mp h₁
    obtain ⟨j,hj,hj'⟩ := (mem _ _ _).mp h₂
    obtain ⟨k,hk,hk'⟩ := (mem _ _ _).mp h₃
    obtain ⟨rfl,rfl⟩ := unique k i j (by omega)
    exact .inl (Fin.ext (by omega))
  have card : t.card = n*Fintype.card I := by simp [t]
  have sub : Fintype.card I ≤ n := by
    rw [← Fintype.card_fin n]
    apply Fintype.card_le_of_injective (fun i => (⟨a i,ha i⟩ : Fin n))
    intro i j h
    have e : a i = a j := congrArg Fin.val h
    exact (unique i j j (by rw [e])).1
  by_contra! big
  have hfar : (graph t).FarFromTriangleFree (δ/36) := by
    apply farFromTriangleFree
    rw [card]
    simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [mul_le_mul_of_nonneg_left big pos.le]
  have count := hfar.le_card_cliqueFinset
  rw [card_triangles,card] at count
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at count
  have ub : (Fintype.card I : ℝ) ≤ n := by exact_mod_cast sub
  change c * _ ≤ _ at count
  nlinarith [mul_lt_mul_of_pos_right large (sq_pos_of_pos pos),
    mul_le_mul_of_nonneg_left ub pos.le, sq_pos_of_pos pos]

/-- If the sums have no other representations, a set of o(n) endpoints
meets every representing edge. The endpoints need not be distinct. -/
lemma few_parents (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → ∀ (I : Type) [Fintype I] (a b : I → ℕ),
      (∀ i, a i < b i) → (∀ i, b i < n) →
      (∀ i j k, a i ≠ b j → a i + b j = a k + b k →
        (a i = a k ∧ b j = b k) ∨ (a i = b k ∧ b j = a k)) →
      ∃ H : Finset ℕ, (H.card : ℝ) ≤ δ*n ∧
        (∀ i, a i ∈ H ∨ b i ∈ H) ∧ (∀ x ∈ H, ∃ i, a i = x ∨ b i = x) := by
  obtain ⟨B,hB⟩ := matching (δ/2) (by positivity)
  refine ⟨B,?_⟩
  intro n hn I _ a b ab bn unique
  let ok (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s,
    a i ≠ b j ∧ (a i = a j → i = j) ∧ (b i = b j → i = j)
  let family := (univ : Finset I).powerset.filter ok
  have empty : ∅ ∈ family := by simp [family,ok]
  obtain ⟨s,hs,maximal⟩ := exists_max_image family Finset.card ⟨_,empty⟩
  have good := (mem_filter.mp hs).2
  have small := hB n hn s (fun i => a i.val) (fun i => b i.val)
    (fun i => (ab _).trans (bn _)) (fun i => bn _) (by
      intro i j k e
      rcases unique _ _ _ (good _ i.property _ j.property).1 e with ⟨h,h'⟩|⟨h,_⟩
      · exact ⟨Subtype.ext ((good _ i.property _ k.property).2.1 h),
          Subtype.ext ((good _ j.property _ k.property).2.2 h')⟩
      exact ((good _ i.property _ k.property).1 h).elim)
  rw [Fintype.card_coe] at small
  let H := s.image a ∪ s.image b
  have ha (i : I) (hi : i ∈ s) : a i ∈ H := mem_union_left _ (mem_image_of_mem a hi)
  have hb (i : I) (hi : i ∈ s) : b i ∈ H := mem_union_right _ (mem_image_of_mem b hi)
  refine ⟨H,?_,?_,?_⟩
  · have le : H.card ≤ s.card+s.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    exact (Nat.cast_le.mpr le).trans (by rw [Nat.cast_add];linarith)
  · intro i
    by_contra! h
    have ne : i ∉ s := fun hi => h.1 (ha i hi)
    have plus : insert i s ∈ family := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
      intro j hj' k hk'
      rcases mem_insert.mp hj' with rfl|hj <;> rcases mem_insert.mp hk' with rfl|hk
      · exact ⟨(ab _).ne,fun _ => rfl,fun _ => rfl⟩
      · exact ⟨fun e => h.1 (e.symm ▸ hb _ hk),fun e => (h.1 (e.symm ▸ ha _ hk)).elim,
          fun e => (h.2 (e.symm ▸ hb _ hk)).elim⟩
      · exact ⟨fun e => h.2 (e ▸ ha _ hj),fun e => (h.1 (e ▸ ha _ hj)).elim,
          fun e => (h.2 (e ▸ hb _ hj)).elim⟩
      exact good _ hj _ hk
    have := maximal _ plus
    rw [card_insert_of_notMem ne] at this
    omega
  intro x hx
  rcases mem_union.mp hx with l|r
  · obtain ⟨i,_,e⟩ := mem_image.mp l
    exact ⟨i,.inl e⟩
  obtain ⟨i,_,e⟩ := mem_image.mp r
  exact ⟨i,.inr e⟩

/-- Only the unordered pairs with distinct entries count. -/
lemma unique_of_new (S : Finset ℕ) {m : ℕ} (hm : m ∈ step S \ S) :
    ∃ a ∈ S, ∃ b ∈ S, a < b ∧ a+b=m ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x+y=m →
        (x=a ∧ y=b) ∨ (x=b ∧ y=a) := by
  obtain ⟨h,no⟩ := mem_sdiff.mp hm
  obtain ⟨_,_,h⟩ := mem_filter.mp ((mem_union.mp h).resolve_left no)
  obtain ⟨⟨a,b⟩,eq⟩ := card_eq_one.mp h
  have pair (x y : ℕ) : (x ∈ S ∧ y ∈ S) ∧ x < y ∧ x+y=m ↔ x=a ∧ y=b := by
    have e := Finset.ext_iff.mp eq (x,y)
    simpa only [mem_filter,mem_product,mem_singleton,Prod.mk.injEq] using e
  obtain ⟨⟨ha,hb⟩,lt,add⟩ := (pair a b).mpr ⟨rfl,rfl⟩
  refine ⟨a,ha,b,hb,lt,add,?_⟩
  intro x hx y hy ne he
  rcases ne.lt_or_gt with h|h
  · exact .inl ((pair x y).mp ⟨⟨hx,hy⟩,h,he⟩)
  exact .inr ((pair y x).mp ⟨⟨hy,hx⟩,h,(add_comm ..).trans he⟩).symm

lemma max_bound (t : ℕ) (x : ℕ) (hx : x ∈ step^[t] ({1,2} : Finset ℕ)) :
    x < 3*2^t := by
  induction t generalizing x with
  | zero =>
    simp at hx
    omega
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hx
    rw [pow_succ]
    by_cases h : x ∈ step^[t] ({1,2} : Finset ℕ)
    · have := ih x h;omega
    obtain ⟨a,ha,b,hb,_,he,_⟩ := unique_of_new _ (mem_sdiff.mpr ⟨hx,h⟩)
    have := ih a ha
    have := ih b hb
    omega

/-- All births at the next simultaneous update have a parent in a subset
of the current stage of size little-o of 2^t. -/
theorem stage_cover (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℕ, ∀ t ≥ B,
      let S := step^[t] ({1,2} : Finset ℕ)
      ∃ H ⊆ S, (H.card : ℝ) ≤ δ*2^t ∧
        ∀ m ∈ step S \ S, ∃ a ∈ H, ∃ b ∈ S, a ≠ b ∧ a+b=m := by
  obtain ⟨B,hB⟩ := few_parents (δ/3) (by positivity)
  refine ⟨B,fun t ht => ?_⟩
  let S := step^[t] ({1,2} : Finset ℕ)
  let F := step S \ S
  choose a ha b hb lt add eq using fun i : F => unique_of_new S i.property
  have big : B ≤ 3*2^t := by have := Nat.lt_pow_self (n := t) (by decide : 1 < 2);omega
  obtain ⟨H,card,cov,sub⟩ := hB _ big F a b lt (fun i => max_bound t _ (hb i))
    (fun i j k ne h => eq k _ (ha i) _ (hb j) ne (h.trans (add k)))
  refine ⟨H,?_,card.trans (by push_cast; exact le_of_eq (by ring)),?_⟩
  · intro x hx
    obtain ⟨i,rfl|rfl⟩ := sub x hx
    · exact ha i
    exact hb i
  intro m hm
  let i : F := ⟨m,hm⟩
  rcases cov i with h|h
  · exact ⟨_,h,_,hb i,(lt i).ne,add i⟩
  exact ⟨_,h,_,ha i,(lt i).ne',(add_comm ..).trans (add i)⟩

/-- Control the logarithmic degree sum at the smaller ends of the new pairs. -/
def H1 : Prop := ∃ C : ℕ, ∀ t : ℕ,
  let S := step^[t] ({1,2} : Finset ℕ)
  let F := step S \ S
  let d (x : ℕ) := (S.filter fun y => x < y ∧ x+y ∈ F).card
  (∑ x ∈ S, d x * Nat.log 2 (d x+1)) ≤ C*2^t

/-- Control the same statistic at the larger ends. -/
def H2 : Prop := ∃ C : ℕ, ∀ t : ℕ,
  let S := step^[t] ({1,2} : Finset ℕ)
  let F := step S \ S
  let d (x : ℕ) := (S.filter fun y => y < x ∧ x+y ∈ F).card
  (∑ x ∈ S, d x * Nat.log 2 (d x+1)) ≤ C*2^t

lemma truncation {H S : Finset ℕ} (sub : H ⊆ S) (d : ℕ → ℕ) (k : ℕ) :
    k*(∑ x ∈ H, d x) ≤ H.card*(k*2^k) + ∑ x ∈ S, d x * Nat.log 2 (d x+1) := by
  calc
    _ ≤ ∑ x ∈ H, (k*2^k + d x * Nat.log 2 (d x+1)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro x _
      by_cases h : d x ≤ 2^k
      · exact le_add_right (Nat.mul_le_mul_left k h)
      have hk : k ≤ Nat.log 2 (d x+1) := Nat.le_log_of_pow_le (by decide) (by omega)
      exact le_add_left (by rw [mul_comm k]; exact Nat.mul_le_mul_left _ hk)
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      exact Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg sub (by intros;omega)) _

lemma births_from_cover (S H : Finset ℕ)
    (cov : ∀ m ∈ step S \ S, ∃ a ∈ H, ∃ b ∈ S, a ≠ b ∧ a+b=m) :
    let F := step S \ S
    let l (x : ℕ) := (S.filter fun y => x < y ∧ x+y ∈ F).card
    let r (x : ℕ) := (S.filter fun y => y < x ∧ x+y ∈ F).card
    F.card ≤ (∑ x ∈ H, l x) + ∑ x ∈ H, r x := by
  intro F l r
  let L (x : ℕ) := S.filter fun y => x < y ∧ x+y ∈ F
  let R (x : ℕ) := S.filter fun y => y < x ∧ x+y ∈ F
  let V (x : ℕ) := ((L x) ∪ R x).image (fun y => x+y)
  have incl : F ⊆ H.biUnion V := by
    intro m hm
    obtain ⟨x,hx,y,hy,ne,eq⟩ := cov m hm
    refine mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,?_,eq⟩⟩
    have e : x+y ∈ F := eq.symm ▸ hm
    rcases ne.lt_or_gt with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,h,e⟩)
  rw [← sum_add_distrib]
  exact ((card_le_card incl).trans card_biUnion_le).trans
    (sum_le_sum fun x _ => card_image_le.trans (card_union_le _ _))

lemma moments (h₁ : H1) (h₂ : H2) :
    ∃ C : ℕ, ∀ k t : ℕ, ∀ H : Finset ℕ,
      let S := step^[t] ({1,2} : Finset ℕ)
      H ⊆ S → (∀ m ∈ step S \ S, ∃ a ∈ H, ∃ b ∈ S, a ≠ b ∧ a+b=m) →
      k*(step S \ S).card ≤ H.card*(2*k*2^k)+C*2^t := by
  obtain ⟨A,hA⟩ := h₁
  obtain ⟨B,hB⟩ := h₂
  refine ⟨A+B,?_⟩
  intro k t H S sub cov
  let F := step S \ S
  let l (x : ℕ) := (S.filter fun y => x < y ∧ x+y ∈ F).card
  let r (x : ℕ) := (S.filter fun y => y < x ∧ x+y ∈ F).card
  have u := (truncation sub l k).trans (Nat.add_le_add_left (hA t) _)
  have v := (truncation sub r k).trans (Nat.add_le_add_left (hB t) _)
  have h := Nat.mul_le_mul_left k (births_from_cover S H cov)
  rw [mul_add] at h
  exact h.trans ((Nat.add_le_add u v).trans_eq (by ring))

lemma new_bound (h₁ : H1) (h₂ : H2) (δ : ℝ) (hd : 0 < δ) :
    ∃ B : ℕ, ∀ t ≥ B,
      let S := step^[t] ({1,2} : Finset ℕ)
      ((step S \ S).card : ℝ) ≤ δ*2^t := by
  obtain ⟨C,hC⟩ := moments h₁ h₂
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(C : ℝ)/δ)
  have pos : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  have c := (div_lt_iff₀ hd).mp hk
  obtain ⟨B,hB⟩ := stage_cover (δ/(4*2^k)) (by positivity)
  refine ⟨B,?_⟩
  intro t ht S
  obtain ⟨H,sub,card,cov⟩ := hB t ht
  have h := hC k t H sub cov
  have he : (k : ℝ)*(step S \ S).card ≤ (H.card : ℝ)*(2*k*2^k)+C*2^t := by
    exact_mod_cast h
  apply le_of_mul_le_mul_left _ pos
  calc
    _ ≤ _ := he
    _ ≤ δ/(4*2^k)*2^t*(2*k*2^k)+(k*δ/2)*2^t := by
      exact add_le_add (mul_le_mul_of_nonneg_right card (by positivity))
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by field_simp;ring

theorem main : H1 → H2 → OMA.R_mo_240196_R1.H1 := by
  intro h₁ h₂ δ hd
  obtain ⟨B,hB⟩ := new_bound h₁ h₂ (δ/2) (by positivity)
  let N (t : ℕ) := ((step^[t] ({1,2} : Finset ℕ)).card : ℝ)
  have estimate (t : ℕ) (ht : B ≤ t) : N t ≤ N B + δ/2*2^t := by
    induction t, ht using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ t ht ih =>
      let S := step^[t] ({1,2} : Finset ℕ)
      have h : N (t+1) = ((step S \ S).card : ℝ) + N t := by
        unfold N
        rw [Function.iterate_succ_apply',← Nat.cast_add]
        exact congrArg Nat.cast (card_sdiff_add_card_eq_card (s:=S) (t:=step S) subset_union_left).symm
      rw [h,pow_succ]
      change ((step S \ S).card : ℝ) + N t ≤ _
      have ht' : ((step S \ S).card : ℝ) ≤ δ/2*2^t := hB t ht
      linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2*N B/δ)
  refine ⟨max B m,fun t ht => ?_⟩
  have hnat : m ≤ 2^t := (le_max_right ..).trans (ht.trans (Nat.lt_pow_self (by decide)).le)
  have h : 2*N B/δ < 2^t := hm.trans_le (by exact_mod_cast hnat)
  change N t ≤ _
  linarith [(div_lt_iff₀ hd).mp h,estimate t ((le_max_left ..).trans ht)]

end OMA.R_mo_240196_R1_H1_R2
end

