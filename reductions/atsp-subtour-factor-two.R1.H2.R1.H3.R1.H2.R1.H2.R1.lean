import OMAReductions.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1

-- Credit: @iKzN with OpenAI Codex
-- Join disjoint cycles by redirecting only the arcs entering representatives.

namespace OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1

open Equiv Equiv.Perm Finset

variable {V : Type} [Fintype V] [DecidableEq V]

-- One representative per cycle, including fixed points.
private theorem representatives (p : Perm V) (free : ∀ i, p i ≠ i) :
    ∃ S : Finset V, 2 * S.card ≤ Fintype.card V ∧
      (∀ i, ∃ a ∈ S, p.SameCycle a i) ∧
      ∀ a ∈ S, ∀ b ∈ S, p.SameCycle a b → a = b := by
  classical
  let T := fun i => univ.filter (fun v => p.SameCycle i v)
  have ex (i) : (T i).Nonempty :=
    ⟨i,mem_filter.mpr ⟨mem_univ _,SameCycle.refl p i⟩⟩
  let r := fun i => (ex i).choose
  have hr (i) : p.SameCycle i (r i) := (mem_filter.mp (ex i).choose_spec).2
  have const {i j} (h : p.SameCycle i j) : r i = r j := by
    have e : T i = T j := by
      ext k
      simp only [T,mem_filter]
      exact and_congr_right fun _ => ⟨fun z => h.symm.trans z, fun z => h.trans z⟩
    unfold r
    congr
  let S := univ.image r
  have uniq : ∀ a ∈ S, ∀ b ∈ S, p.SameCycle a b → a = b := by
    intro a ha b hb h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact const ((hr i).trans (h.trans (hr j).symm))
  refine ⟨S,?_,fun i => ⟨r i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,(hr i).symm⟩,uniq⟩
  have dis : Disjoint S (S.image p) := by
    rw [disjoint_left]
    intro i hi hm
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    exact free j (uniq (p j) hi j hj (sameCycle_apply_left.mpr (SameCycle.refl p j)))
  have h := card_le_univ (S ∪ S.image p)
  rwa [card_union_of_disjoint dis,card_image_of_injective S p.injective,← two_mul] at h

-- Redirect just the arcs entering the chosen representatives.
private theorem stitch (p q : Perm V) (S : Finset V)
    (cover : ∀ i, ∃ a ∈ S, p.SameCycle a i)
    (unique : ∀ a ∈ S, ∀ b ∈ S, p.SameCycle a b → a = b)
    (outside : ∀ i, i ∉ S → q i = i)
    (tour : ∀ a ∈ S, ∀ b ∈ S, q.SameCycle a b) :
    ∀ x y, (q * p).SameCycle x y := by
  have walk (a) (ha : a ∈ S) (i) (hi : p.SameCycle a i) :
      (q * p).SameCycle a i := by
    obtain ⟨k,rfl⟩ := hi.exists_nat_pow_eq
    clear hi
    induction k with
    | zero => simp [SameCycle.refl]
    | succ k ih =>
      rw [pow_succ',Perm.mul_apply]
      by_cases h : p ((p ^ k) a) ∈ S
      · have he := unique a ha _ h
          (sameCycle_apply_right.mpr (sameCycle_pow_right.mpr (SameCycle.refl p a)))
        rw [← he]
      · have e := sameCycle_apply_right.mpr ih
        rw [Perm.mul_apply,outside _ h] at e
        exact e
  intro x y
  obtain ⟨a,ha,ax⟩ := cover x
  obtain ⟨b,hb,by'⟩ := cover y
  refine (walk a ha x ax).symm.trans (SameCycle.trans ?_ (walk b hb y by'))
  obtain ⟨k,hk⟩ := (tour a ha b hb).exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => simp [SameCycle.refl]
  | succ k ih =>
    rw [pow_succ',Perm.mul_apply]
    by_cases h : (q ^ k) a ∈ S
    · have hp := walk _ h (p.symm ((q ^ k) a))
        (sameCycle_symm_apply_right.mpr (SameCycle.refl _ _))
      have hq := sameCycle_apply_right.mpr hp
      rw [Perm.mul_apply, p.apply_symm_apply] at hq
      exact ih.trans hq
    · rwa [outside _ h]

variable {n b : ℕ}

private theorem fromCycle (hn : 0 < n) (c : Fin n → Fin n → ℕ)
    (tour : ∀ p : Perm (Fin n), b ≤ ∑ i : Fin n,
        c (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩))
    (p : Perm (Fin n)) (hc : ∀ x y, p.SameCycle x y) :
    b ≤ ∑ i, c i (p i) := by
  let a : Fin n := ⟨0,hn⟩
  have cyc : p.IsCycleOn (↑(univ : Finset (Fin n))) := by
    refine ⟨?_,fun i _ j _ => hc i j⟩
    rw [coe_univ]
    exact Set.bijOn_univ.mpr p.bijective
  let f := fun i : Fin n => (p ^ i.val) a
  have same {k l : ℕ} : (p ^ k) a = (p ^ l) a ↔ k % n = l % n := by
    rw [cyc.pow_apply_eq_pow_apply (mem_univ a), card_univ,Fintype.card_fin]
    rfl
  have inj : Function.Injective f := by
    intro i j h
    apply Fin.ext
    simpa [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using same.mp h
  let r := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  have succ (i : Fin n) : r ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩ = p (r i) := by
    change (p ^ ((i.val + 1) % n)) a = p ((p ^ i.val) a)
    rw [← Perm.mul_apply,← pow_succ',same,Nat.mod_mod]
  have h := tour r
  simp_rw [succ] at h
  rwa [← (r.sum_comp (fun i => c i (p i)))]

private theorem oriented (c : Fin n → Fin n → ℕ)
    (zero : ∀ i, c i i = 0) (S : Finset (Fin n))
    (a y z : Fin n) (ay : a ≠ y) (az : a ≠ z) (yz : y ≠ z)
    (tri : S = {a,y,z}) (low : 2 * (c a y + c y z + c z a) < b) :
    ∃ q : Perm (Fin n), (∀ i, i ∉ S → q i = i) ∧
      (∀ i ∈ S, ∀ j ∈ S, q.SameCycle i j) ∧ 2 * (∑ i, c i (q i)) < b := by
  subst S
  let q := Equiv.swap a y * Equiv.swap y z
  have qa : q a = y := by simp [q,swap_apply_of_ne_of_ne ay az]
  have qy : q y = z := by simp [q,swap_apply_of_ne_of_ne az.symm yz.symm]
  have qz : q z = a := by simp [q]
  have away (i : Fin n) (hi : i ∉ ({a,y,z} : Finset _)) : q i = i := by
    simp at hi
    simp [q,swap_apply_of_ne_of_ne hi.2.1 hi.2.2,swap_apply_of_ne_of_ne hi.1 hi.2.1]
  have reach (i) (hi : i ∈ ({a,y,z} : Finset _)) : q.SameCycle a i := by
    simp at hi
    have q1 : q.SameCycle a y := ⟨1,by simpa using qa⟩
    rcases hi with rfl | rfl | rfl
    · exact SameCycle.rfl
    · exact q1
    · exact q1.trans ⟨1,by simpa using qy⟩
  refine ⟨q,away,fun i hi j hj => (reach i hi).symm.trans (reach j hj),?_⟩
  rw [← sum_subset (subset_univ ({a,y,z} : Finset _)) (fun i _ hi => by rw [away i hi,zero])]
  simpa [ay,az,yz,qa,qy,qz,add_assoc] using low

private theorem connect (c : Fin n → Fin n → ℕ)
    (zero : ∀ i, c i i = 0)
    (low : ∀ a y z, 2 * min (c a y + c y z + c z a) (c a z + c z y + c y a) < b)
    (S : Finset (Fin n)) (hs : S.card ≤ 3) (ne : S.Nonempty) :
    ∃ q : Perm (Fin n), (∀ i, i ∉ S → q i = i) ∧
      (∀ i ∈ S, ∀ j ∈ S, q.SameCycle i j) ∧ 2 * (∑ i, c i (q i)) < b := by
  have pos := card_pos.mpr ne
  rcases (show S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega) with h|h|h
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    refine ⟨1,fun i _ => rfl,?_,?_⟩
    · intro i hi j hj
      rw [mem_singleton.mp hi,mem_singleton.mp hj]
    · simpa [zero] using low a a a
  · obtain ⟨a,y,ay,rfl⟩ := card_eq_two.mp h
    let q := Equiv.swap a y
    have away (i) (hi : i ∉ ({a,y} : Finset _)) : q i = i := by
      simp at hi
      exact swap_apply_of_ne_of_ne hi.1 hi.2
    refine ⟨q,away,?_,?_⟩
    · intro i hi j hj
      exact (isCycleOn_swap ay).2 (by simpa using hi) (by simpa using hj)
    · rw [← sum_subset (subset_univ ({a,y} : Finset _)) (fun i _ hi => by rw [away i hi,zero])]
      simpa [q,ay,zero] using low a y a
  · obtain ⟨a,y,z,ay,az,yz,rfl⟩ := card_eq_three.mp h
    have e := low a y z
    rcases le_total (c a y + c y z + c z a) (c a z + c z y + c y a) with h|h
    · rw [min_eq_left h] at e
      exact oriented c zero _ a y z ay az yz rfl e
    · rw [min_eq_right h] at e
      exact oriented c zero _ a z y az ay yz.symm (by ext i; simp [or_comm]) e

/-- A low-cost balanced flow has a supported cheap cover. It also has a
cheap derangement on the full vertex set which crosses the cost threshold
under every nontrivial rewiring of at most one incoming arc per cycle. -/
def H1 : Prop :=
  ∀ (n d b : ℕ) (x c : Fin n → Fin n → ℕ),
    (∀ i, (∑ j, x i j) = d) → (∀ j, (∑ i, x i j) = d) → (∀ i, x i i = 0) →
    2 * (∑ i, ∑ j, c i j * x i j) < d * b →
    (∃ p : Perm (Fin n), (∀ i, x i (p i) ≠ 0) ∧ 2 * (∑ i, c i (p i)) < b) ∧
    ∃ p : Perm (Fin n), (∀ i, p i ≠ i) ∧ 2 * (∑ i, c i (p i)) < b ∧
      ∀ q : Perm (Fin n), q ≠ 1 →
        (∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j) →
        b ≤ 2 * (∑ i, c i (q (p i)))

/-- Only instances with at least eight vertices and no cheap cover
with at most three cycles remain. -/
def H2 : Prop :=
  ∀ (n : ℕ) (hn : 8 ≤ n) (d b : ℕ),
    3 ≤ d → d ≤ (max n (n*n/4)) ^ (n*n) → 5 ≤ b → b ≤ (max 3 n) ^ (n*n) →
    ∀ x c : Fin n → Fin n → ℕ,
      let separated := fun (L k : ℕ) (a : Fin n → Fin n → ℕ) =>
        ∀ q : ℕ, 0 < q → q < k → ∃ i j, ∀ t : ℕ, t ≤ q →
          (k : ℤ) ≤ L * |(k : ℤ) * t - (q : ℤ) * a i j|
      separated (max n (n*n/4)) d x → separated (max 3 n) b c →
      (∀ u v, x u v < d) → (∃ u v, 2 * x u v ≠ d ∧ 0 < x u v) →
      (∀ u, x u u = 0) →
      (∀ u, (∑ v, x u v) = d) → (∀ v, (∑ u, x u v) = d) →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
        d ≤ ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, x u v) →
      (∃ i j, 0 < c i j ∧ 0 < c j i) →
      (∀ a y z, 2 * min (c a y + c y z + c z a) (c a z + c z y + c y a) < b) → (∀ u, c u u = 0) →
      (∀ u v w, c u w ≤ c u v + c v w) →
      (∀ p : Equiv.Perm (Fin n), b ≤ ∑ i : Fin n,
        c (p i) (p ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩)) →
      (∀ (p : Perm (Fin n)) (S : Finset (Fin n)), 2 * (∑ i, c i (p i)) ≤ b →
        (∀ i, ∃ a ∈ S, p.SameCycle a i) →
        (∀ a ∈ S, ∀ j ∈ S, p.SameCycle a j → a = j) → 4 ≤ S.card) →
      (∃ p : Perm (Fin n), (∀ i, x i (p i) ≠ 0) ∧ 2 * (∑ i, c i (p i)) < b) →
      (∃ p : Perm (Fin n), (∀ i, p i ≠ i) ∧ 2 * (∑ i, c i (p i)) < b ∧
        ∀ q : Perm (Fin n), q ≠ 1 →
          (∀ i j, q i ≠ i → q j ≠ j → p.SameCycle i j → i = j) →
          b ≤ 2 * (∑ i, c i (q (p i)))) →
      d * b ≤ 2 * ∑ u, ∑ v, c u v * x u v

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro extract residual n hn d b hd hd' hb hb' x c
  dsimp only
  intro sx sc small frac diag out inc cut pos low zero tri tour
  have large (p : Perm (Fin n)) (S : Finset (Fin n)) (cp : 2 * (∑ i, c i (p i)) ≤ b)
      (cov : ∀ i, ∃ a ∈ S, p.SameCycle a i)
      (uniq : ∀ a ∈ S, ∀ j ∈ S, p.SameCycle a j → a = j) : 4 ≤ S.card := by
    by_contra! h
    obtain ⟨a,ha,_⟩ := cov ⟨0,by omega⟩
    obtain ⟨q,away,together,cq⟩ := connect c zero low S (by omega) ⟨a,ha⟩
    have full := stitch p q S cov uniq away together
    have bound := fromCycle (by omega) c tour (q * p) full
    have hcost : ∑ i, c i ((q*p) i) ≤ (∑ i, c i (p i)) + ∑ i, c i (q i) := by
      rw [← Equiv.sum_comp p (fun i => c i (q i)),← sum_add_distrib]
      exact sum_le_sum fun i _ => tri i (p i) (q (p i))
    omega
  by_contra! bad
  obtain ⟨supported,blocked⟩ := extract n d b x c out inc diag bad
  have eight : 8 ≤ n := by
    obtain ⟨p,free,cp,_⟩ := blocked
    obtain ⟨S,hs,cov,uniq⟩ := representatives p free
    rw [Fintype.card_fin] at hs
    have := large p S cp.le cov uniq
    omega
  exact bad.not_ge (residual n eight d b hd hd' hb hb' x c sx sc small frac diag
    out inc cut pos low zero tri tour large supported blocked)

end OMA.R_atsp_subtour_factor_two_R1_H2_R1_H3_R1_H2_R1_H2_R1
