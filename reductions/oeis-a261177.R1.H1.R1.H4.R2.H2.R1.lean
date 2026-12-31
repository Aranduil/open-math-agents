import OMAReductions.R_oeis_a261177_R1_H1_R1_H4_R2

/- Delacorte upper bounds, sides 10 and 11. Credit @Magicalliuning,
AI-assisted. Reduce the full prime assignment on every canonical composite
placement to a rectangular cover with exactly m squared matching edges.
Here m counts the primes at most half the number of cells. Eliminate
the row constants first using the spatial moments. For each live prime
retain any m highest-paying holes, with arbitrary tie breaking. Hall's
theorem moves all discarded choices into the retained lists simultaneously.
The theorem short_iff proves the converse too. No restrictions on the
radii of the free labels are used. These are smaller upper-bound problems,
not a decision of the maxima. Earlier coprime-label assignment searches
include Ho2ru and Loungeless. The assignment duality is from the parent. -/
namespace OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1
open Finset
open scoped Classical

section
variable {P R : Type} [Fintype P] [Fintype R]

theorem exists_top (w : P → R → ℤ) (n : Fintype.card P ≤ Fintype.card R) :
    ∃ S : P → Finset R, (∀ i, (S i).card = Fintype.card P ∧ ∀ j, j ∉ S i → ∀ k ∈ S i, w i j ≤ w i k) := by
  have pick (i : P) : ∃ s : Finset R, s.card = Fintype.card P ∧
      ∀ j, j ∉ s → ∀ k ∈ s, w i j ≤ w i k := by
    let a := powersetCard (Fintype.card P) (univ : Finset R)
    have ne : a.Nonempty := powersetCard_nonempty.mpr (by simpa using n)
    obtain ⟨s,hs,best⟩ := exists_max_image a (fun t => ∑ j ∈ t, w i j) ne
    have size := (mem_powersetCard.mp hs).2
    refine ⟨s,size,?_⟩
    intro j hj k hk
    have f : j ∉ s.erase k := fun h => hj (mem_of_mem_erase h)
    have hit : insert j (s.erase k) ∈ a :=
      mem_powersetCard.mpr ⟨subset_univ _,by rw [card_insert_of_notMem f,card_erase_add_one hk,size]⟩
    have q := best _ hit
    rw [sum_insert f] at q
    have z := sum_erase_add _ (w i) hk
    linarith
  choose S h using pick
  exact ⟨S,h⟩

omit [Fintype R] in
/-- Every injection can be replaced on the omitted edges without decreasing
    any payoff. All retained edges are kept, even if other edges tie. -/
theorem improve {w : P → R → ℤ} {S : P → Finset R} (top : (∀ i, (S i).card = Fintype.card P ∧ ∀ j, j ∉ S i → ∀ k ∈ S i, w i j ≤ w i k))
    (f : P → R) (inj : Function.Injective f) :
    ∃ g : P → R, Function.Injective g ∧ ∀ i, g i ∈ S i ∧
      (f i ∈ S i → g i = f i) ∧ w i (f i) ≤ w i (g i) := by
  let t (i : P) : Finset R := if f i ∈ S i then {f i} else S i
  have hall (s : Finset P) : s.card ≤ (s.biUnion t).card := by
    by_cases h : ∀ i ∈ s, f i ∈ S i
    · have a : s.image f ⊆ s.biUnion t := by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact mem_biUnion.mpr ⟨i,hi,by simp [t,h i hi]⟩
      exact (card_image_of_injective s inj).symm.le.trans (card_le_card a)
    push Not at h
    obtain ⟨i,hi,u⟩ := h
    have sub : S i ⊆ s.biUnion t := by
      intro j hj
      exact mem_biUnion.mpr ⟨i,hi,by simpa only [t,if_neg u] using hj⟩
    exact (card_le_univ s).trans ((top i).1.symm.le.trans (card_le_card sub))
  obtain ⟨g,ig,allow⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨g,ig,?_⟩
  intro i
  have r := allow i
  by_cases h : f i ∈ S i
  · have eq : g i = f i := by simpa [t,h] using r
    rw [eq];exact ⟨h,fun _ => rfl,le_rfl⟩
  have ok : g i ∈ S i := by simpa [t,h] using r
  exact ⟨ok,fun bad => (h bad).elim,(top i).2 _ h _ ok⟩

variable (A : P → Prop) [DecidablePred A] (w : P → R → ℤ)

omit [Fintype R] in
theorem partial_sum (f : P → R) (z : ∀ i, ¬A i → ∀ j, w i j = 0) :
    ∑ i, w i (f i) = ∑ i : Subtype A, w i.val (f i.val) := by
  rw [← Equiv.sum_comp (Equiv.sumCompl A) (fun i => w i (f i)),Fintype.sum_sum_type]
  have e (i : {i // ¬A i}) : w i.val (f i.val) = 0 := z _ i.property _
  change (∑ i : Subtype A, w i.val (f i.val)) + (∑ i : {i // ¬ A i}, w i.val (f i.val)) = _
  simp only [e,sum_const_zero,add_zero]

theorem active_prices (e : P ≃ R) (z : ∀ i, ¬A i → ∀ j, w i j = 0) :
    ∃ (u : Subtype A → ℤ) (v : R → ℤ) (f : P ≃ R),
      (∀ i j, w i.val j ≤ u i + v j) ∧ (∀ j, 0 ≤ v j) ∧
      (∑ i, u i) + (∑ j, v j) ≤ ∑ i, w i (f i) := by
  obtain ⟨a,b,f,cov,eq⟩ := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.prices e w
  have shift : ∃ s : ℤ, (∀ j, s ≤ b j) ∧ (∀ i, ¬A i → 0 ≤ a i + s) := by
    cases isEmpty_or_nonempty R with
    | inl h =>
      let _ := h
      exact ⟨0,fun j => isEmptyElim j,fun i => isEmptyElim (f i)⟩
    | inr h =>
      obtain ⟨j,_,low⟩ := exists_min_image (univ : Finset R) b univ_nonempty
      refine ⟨b j,fun k => low k (mem_univ _),fun i hi => ?_⟩
      simpa only [z i hi j] using cov i j
  obtain ⟨s,low,nonneg⟩ := shift
  refine ⟨fun i => a i.val + s,fun j => b j - s,f,?_,fun j => sub_nonneg.mpr (low j),?_⟩
  · intro i j;linarith [cov i.val j]
  have all : (∑ i, (a i + s)) = (∑ i : Subtype A, (a i.val + s)) +
      ∑ i : {i // ¬A i}, (a i.val + s) := by
    rw [← Equiv.sum_comp (Equiv.sumCompl A) (fun i => a i + s),Fintype.sum_sum_type];rfl
  have h : (∑ i : Subtype A, (a i.val + s)) ≤ ∑ i, (a i + s) := by
    rw [all]
    exact le_add_of_nonneg_right (sum_nonneg (fun i _ => nonneg _ i.property))
  refine (add_le_add_left h _).trans ?_
  rw [← eq,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,card_univ,card_univ,Fintype.card_congr e]
  exact le_of_eq (by abel)


theorem short_iff (e : P ≃ R) (z : ∀ i, ¬A i → ∀ j, w i j = 0)
    (v : Subtype A → R → ℤ) (c : Subtype A → ℤ)
    (eq : ∀ i j, w i.val j = v i j + c i) (B U : ℤ) :
    (∃ (a : P → ℤ) (b : R → ℤ), (∀ i j, w i j ≤ a i + b j) ∧
      B + 2 * ((∑ i, a i) + ∑ j, b j) < U) ↔
    ∃ (S : Subtype A → Finset R) (a : Subtype A → ℤ) (b : R → ℤ),
      (∀ i, (S i).card = Fintype.card (Subtype A) ∧
        ∀ j, j ∉ S i → ∀ k ∈ S i, v i j ≤ v i k) ∧
      (∀ i, ∀ j ∈ S i, v i j ≤ a i + b j) ∧ (∀ j, 0 ≤ b j) ∧
      B + 2 * ((∑ i, c i) + (∑ i, a i) + ∑ j, b j) < U := by
  constructor
  · rintro ⟨a,b,cov,lt⟩
    obtain ⟨u,y,f,uc,yn,uf⟩ := active_prices A w e z
    have n : Fintype.card (Subtype A) ≤ Fintype.card R :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (Fintype.card_congr e).le
    obtain ⟨S,t⟩ := exists_top v n
    refine ⟨S,fun i => u i - c i,y,t,?_,yn,?_⟩
    · intro i j _
      have h := uc i j
      rw [eq] at h
      linarith
    rw [sum_sub_distrib]
    have p := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.pay f cov
    linarith
  rintro ⟨S,a,b,t,cov,bn,lt⟩
  obtain ⟨u,y,f,co,eqf⟩ := OMA.R_oeis_a261177_R1_H1_R1_H4_R2.prices e w
  refine ⟨u,y,co,?_⟩
  obtain ⟨g,hg,hit⟩ := improve (w:=v) (S:=S) t (fun i => f i.val)
    (f.injective.comp Subtype.val_injective)
  have sub : ∑ i, b (g i) ≤ ∑ j, b j := by
    rw [← sum_image (f:=b) (g:=g) hg.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => bn j)
  have part : ∑ i, v i (f i.val) ≤ (∑ i, a i) + ∑ j, b j := by
    refine (sum_le_sum (s:=univ) (fun i _ => (hit i).2.2.trans (cov i _ (hit i).1))).trans ?_
    rw [sum_add_distrib]
    exact add_le_add_right sub _
  rw [eqf,partial_sum A w _ z]
  simp only [eq,sum_add_distrib]
  linarith

end

theorem single_row {I : Type} [Fintype I] (w x y : I → ℤ) (u v : ℤ) :
    (∑ j, w j * ((u - x j)^2 + (v - y j)^2)) =
      (∑ j, w j) * (u^2 + v^2) - 2 * (∑ j, w j * x j) * u -
      2 * (∑ j, w j * y j) * v + (∑ j, w j * ((x j)^2 + (y j)^2)) := by
  simp only [sum_mul,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem common {N : ℕ} (i j : Fin N) (h : i ≠ j) :
    Nat.gcd (i.val+1) (j.val+1) ≤ N/2 := by
  by_contra gt
  have l := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_pos i.val).ne'
    (Nat.gcd_dvd_left (i.val+1) (j.val+1)) (by omega)
  have r := Nat.eq_of_dvd_of_lt_two_mul (Nat.succ_pos j.val).ne'
    (Nat.gcd_dvd_right (i.val+1) (j.val+1)) (by omega)
  exact h (Fin.ext (Nat.succ.inj (l.trans r.symm)))

def H1 : Prop := ∀ n : ℕ, n = 10 →
    let T := ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      let P := {i // ¬C i}
      let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
      let X (s : S) : ℤ := s.1.val
      let Y (s : S) : ℤ := s.2.val
      let a (i : Subtype A) (j : Subtype C) := W i.val.val j.val - 1
      let w (i : Subtype A) (s : R) :=
        (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
        2 * (∑ j, a i j * X (x j)) * X s.val -
        2 * (∑ j, a i j * Y (x j)) * Y s.val
      let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
      ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
        (∀ i, (L i).card = Fintype.card (Subtype A) ∧
          ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
        (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1)

def H2 : Prop := ∀ n : ℕ, n = 11 →
    let T := ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0
    let I := Fin (n*n)
    let S := Fin n × Fin n
    let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
    let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
    let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
    let key := fun x : {i // C i} → S => toLex (fun i => finProdFinEquiv (x i))
    ∀ x : {i // C i} → S, Function.Injective x →
      (∀ (g : Equiv.Perm I) (h : Equiv.Perm S) (y : {i // C i} → S),
        (∀ i j, i ≠ j → W (g i) (g j) = W i j) →
        (∀ s t, D (h s) (h t) = D s t) →
        (∀ i, ∃ j : {j // C j}, g i.val = j.val ∧ y i = h (x j)) →
        key x ≤ key y) →
      let R := {s // s ∉ Set.range x}
      let P := {i // ¬C i}
      let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
      let X (s : S) : ℤ := s.1.val
      let Y (s : S) : ℤ := s.2.val
      let a (i : Subtype A) (j : Subtype C) := W i.val.val j.val - 1
      let w (i : Subtype A) (s : R) :=
        (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
        2 * (∑ j, a i j * X (x j)) * X s.val -
        2 * (∑ j, a i j * Y (x j)) * Y s.val
      let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
      ∃ (L : Subtype A → Finset R) (u : Subtype A → ℤ) (v : R → ℤ),
        (∀ i, (L i).card = Fintype.card (Subtype A) ∧
          ∀ s, s ∉ L i → ∀ t ∈ L i, w i s ≤ w i t) ∧
        (∀ i, ∀ s ∈ L i, w i s ≤ u i + v s) ∧ (∀ s, 0 ≤ v s) ∧
        (∑ s, ∑ t, D s t) +
        (∑ i : {i // C i}, ∑ j : {j // C j}, (W i.val j.val - 1) * D (x i) (x j)) +
        2 * ((∑ i, b i) + (∑ i, u i) + ∑ s, v s) < 2*((T:ℤ)+1)

set_option maxHeartbeats 1800000 in
theorem main : H1 → H2 → OMA.R_oeis_a261177_R1_H1_R1_H4_R2.H2 := by
  intro left right n nh
  dsimp only
  intro x hx canon
  let T := ([0,0,10,180,1392,6149,21350,57192,137617,298864,593378,1101739,1936342,3216080] : List ℕ).getD n 0
  let I := Fin (n*n)
  let S := Fin n × Fin n
  let C (i : I) := ¬(i.val+1 = 1 ∨ Nat.Prime (i.val+1))
  let W (i j : I) : ℤ := Nat.gcd (i.val+1) (j.val+1)
  let D (s t : S) : ℤ := ((s.1.val : ℤ) - t.1.val)^2 + ((s.2.val : ℤ) - t.2.val)^2
  let R := {s // s ∉ Set.range x}
  let P := {i // ¬C i}
  let A (i : P) := 1 < i.val.val+1 ∧ i.val.val+1 ≤ n*n/2
  let X (s : S) : ℤ := s.1.val
  let Y (s : S) : ℤ := s.2.val
  let a (i : Subtype A) (j : Subtype C) := W i.val.val j.val - 1
  let w (i : Subtype A) (s : R) :=
      (∑ j, a i j) * ((X s.val)^2 + (Y s.val)^2) -
      2 * (∑ j, a i j * X (x j)) * X s.val -
      2 * (∑ j, a i j * Y (x j)) * Y s.val
  let b (i : Subtype A) := ∑ j, a i j * ((X (x j))^2 + (Y (x j))^2)
  have e : Nonempty (P ≃ R) := by
    have h := Fintype.card_congr (Equiv.ofInjective x hx)
    have size : Fintype.card I = Fintype.card S := Fintype.card_congr
      (finProdFinEquiv (m:=n) (n:=n)).symm
    refine ⟨Fintype.equivOfCardEq ?_⟩
    unfold P R
    rw [Fintype.card_subtype_compl C,Fintype.card_subtype_compl (fun j => j ∈ Set.range x)]
    exact congrArg₂ Nat.sub size h
  let gain (i : P) (s : R) := ∑ j : Subtype C, (W i.val j.val - 1) * D s.val (x j)
  have free : ∀ i, ¬A i → ∀ j, gain i j = 0 := by
    intro i hi j
    apply sum_eq_zero
    intro k _
    have ne : i.val ≠ k.val := fun h => i.property (h.symm ▸ k.property)
    have one : W i.val k.val = 1 := by
      rcases not_not.mp i.property with u|p
      · simp [W,u]
      have low := common _ _ ne
      have h := (p.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left _ (k.val.val+1))).resolve_right
        (by intro eq; exact hi ⟨p.one_lt,eq ▸ low⟩)
      unfold W;rw [h];rfl
    rw [one,sub_self,zero_mul]
  have moment (i : Subtype A) (s : R) : gain i.val s = w i s + b i :=
    single_row (a i) (fun j => X (x j)) (fun j => Y (x j)) (X s.val) (Y s.val)
  obtain ⟨equiv⟩ := e
  have h := short_iff A gain equiv free w b moment
    ((∑ s, ∑ t, D s t) + (∑ i : Subtype C, ∑ j : Subtype C,
      (W i.val j.val - 1) * D (x i) (x j))) (2*((T:ℤ)+1))
  rcases nh with u|u
  · exact h.mpr (left n u x hx canon)
  exact h.mpr (right n u x hx canon)
end OMA.R_oeis_a261177_R1_H1_R1_H4_R2_H2_R1
