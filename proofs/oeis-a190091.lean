import OMAStatements.S_oeis_a190091

namespace OMA.S_oeis_a190091

open Finset




/-! ## Diagonals -/

lemma sq_sum_pos (a b : ℤ) (h : a ≠ 0 ∨ b ≠ 0) : 0 < a ^ 2 + b ^ 2 := by
  rcases h with h | h <;> positivity

/-- A vector orthogonal to two orthogonal nonzero vectors of the plane is zero. -/
lemma vec2 (a1 a2 b1 b2 m1 m2 : ℤ) (hA : a1 ≠ 0 ∨ a2 ≠ 0) (hB : b1 ≠ 0 ∨ b2 ≠ 0)
    (hAB : a1 * b1 + a2 * b2 = 0) (hAM : a1 * m1 + a2 * m2 = 0) (hBM : b1 * m1 + b2 * m2 = 0) :
    m1 = 0 ∧ m2 = 0 := by
  have hdet : (a1 * b2 - a2 * b1) ^ 2 = (a1 ^ 2 + a2 ^ 2) * (b1 ^ 2 + b2 ^ 2) := by
    linear_combination (-(a1 * b1 + a2 * b2)) * hAB
  have hd : a1 * b2 - a2 * b1 ≠ 0 := by
    have : 0 < (a1 * b2 - a2 * b1) ^ 2 :=
      hdet.symm ▸ mul_pos (sq_sum_pos _ _ hA) (sq_sum_pos _ _ hB)
    exact fun e => by simp [e] at this
  have hM1 : m1 * (a1 * b2 - a2 * b1) = 0 := by linear_combination b2 * hAM - a2 * hBM
  have hM2 : m2 * (a1 * b2 - a2 * b1) = 0 := by linear_combination a1 * hBM - b1 * hAM
  exact ⟨(mul_eq_zero.1 hM1).resolve_right hd, (mul_eq_zero.1 hM2).resolve_right hd⟩

/-- The diagonals of an equilateral quadrilateral bisect each other at a right angle. -/
lemma dg_int (p1 p2 q1 q2 r1 r2 s1 s2 : ℤ) (hA : p1 - r1 ≠ 0 ∨ p2 - r2 ≠ 0)
    (hB : q1 - s1 ≠ 0 ∨ q2 - s2 ≠ 0)
    (h1 : (p1 - q1) ^ 2 + (p2 - q2) ^ 2 = (q1 - r1) ^ 2 + (q2 - r2) ^ 2)
    (h2 : (q1 - r1) ^ 2 + (q2 - r2) ^ 2 = (r1 - s1) ^ 2 + (r2 - s2) ^ 2)
    (h3 : (r1 - s1) ^ 2 + (r2 - s2) ^ 2 = (s1 - p1) ^ 2 + (s2 - p2) ^ 2) :
    p1 + r1 = q1 + s1 ∧ p2 + r2 = q2 + s2 ∧ (p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2) = 0 := by
  have hAM2 : 2 * ((p1 - r1) * (p1 + r1 - q1 - s1) + (p2 - r2) * (p2 + r2 - q2 - s2)) = 0 := by
    linear_combination h1 - h3
  have hAB2 : 2 * ((p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2)) = 0 := by
    linear_combination -h1 - h3
  have hBM2 : 2 * ((q1 - s1) * (p1 + r1 - q1 - s1) + (q2 - s2) * (p2 + r2 - q2 - s2)) = 0 := by
    linear_combination -h1 - 2 * h2 - h3
  have hAB : (p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2) = 0 := by omega
  obtain ⟨e1, e2⟩ := vec2 (p1 - r1) (p2 - r2) (q1 - s1) (q2 - s2) (p1 + r1 - q1 - s1)
    (p2 + r2 - q2 - s2) hA hB hAB (by omega) (by omega)
  exact ⟨by omega, by omega, hAB⟩

/-- Conversely, two segments that bisect each other at a right angle are the diagonals of an
equilateral quadrilateral. -/
lemma sides_int (p1 p2 q1 q2 r1 r2 s1 s2 : ℤ) (e1 : p1 + r1 = q1 + s1) (e2 : p2 + r2 = q2 + s2)
    (hAB : (p1 - r1) * (q1 - s1) + (p2 - r2) * (q2 - s2) = 0) :
    (p1 - q1) ^ 2 + (p2 - q2) ^ 2 = (q1 - r1) ^ 2 + (q2 - r2) ^ 2 ∧
    (q1 - r1) ^ 2 + (q2 - r2) ^ 2 = (r1 - s1) ^ 2 + (r2 - s2) ^ 2 ∧
    (r1 - s1) ^ 2 + (r2 - s2) ^ 2 = (s1 - p1) ^ 2 + (s2 - p2) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (p1 - r1) * e1 + (p2 - r2) * e2 - hAB
  · linear_combination (-(q1 - s1)) * e1 + (-(q2 - s2)) * e2 + hAB
  · linear_combination (-(p1 - r1)) * e1 + (-(p2 - r2)) * e2 - hAB

/-- The segments pr and qs bisect each other at a right angle (integer coordinates). -/
def Dg {k m : ℕ} (p r q s : Fin k × Fin m) : Prop :=
  (p.1 : ℤ) + r.1 = q.1 + s.1 ∧ (p.2 : ℤ) + r.2 = q.2 + s.2 ∧
    ((p.1 : ℤ) - r.1) * ((q.1 : ℤ) - s.1) + ((p.2 : ℤ) - r.2) * ((q.2 : ℤ) - s.2) = 0

instance {k m : ℕ} (p r q s : Fin k × Fin m) : Decidable (Dg p r q s) := by
  unfold Dg; infer_instance

lemma dg_swap1 {k m : ℕ} {p r q s : Fin k × Fin m} (h : Dg p r q s) : Dg r p q s := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linear_combination -h3⟩

lemma dg_swap2 {k m : ℕ} {p r q s : Fin k × Fin m} (h : Dg p r q s) : Dg p r s q := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linear_combination -h3⟩

lemma dg_swap3 {k m : ℕ} {p r q s : Fin k × Fin m} (h : Dg p r q s) : Dg q s p r := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by linarith, by linarith, by linear_combination h3⟩

lemma ne_int {k m : ℕ} {p r : Fin k × Fin m} (h : p ≠ r) :
    (p.1 : ℤ) - r.1 ≠ 0 ∨ (p.2 : ℤ) - r.2 ≠ 0 := by
  by_contra! he
  exact h (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-! ## Rhombuses as canonical tuples -/

/-- The row-major index of a point. -/
def ix {k m : ℕ} (p : Fin k × Fin m) : ℕ := p.2 * k + p.1

lemma ix_inj {k m : ℕ} {p q : Fin k × Fin m} (h : ix p = ix q) : p = q := by
  unfold ix at h
  have e : p.1.val = q.1.val := by
    simpa [Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt] using congrArg (· % k) h
  rw [e] at h
  exact Prod.ext (Fin.ext e) (Fin.ext (Nat.eq_of_mul_eq_mul_right (by omega : 0 < k) (Nat.add_right_cancel h)))

/-- A rhombus as a tuple: its diagonals pr and qs, p the first of the four points in row-major
order, and q before s. -/
def CanR {k m : ℕ}
    (t : (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m) × (Fin k × Fin m)) : Prop :=
  Dg t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ ix t.1 < ix t.2.1 ∧ ix t.1 < ix t.2.2.1 ∧ ix t.2.2.1 < ix t.2.2.2

instance {k m : ℕ} : DecidablePred (CanR (k := k) (m := m)) := fun t => by
  unfold CanR; infer_instance

-- The two diagonals have the same midpoint, so r has the greatest index.
lemma ordered {k m : ℕ} {p r q s : Fin k × Fin m} (h : CanR (p,r,q,s)) :
    ix p < ix q ∧ ix q < ix s ∧ ix s < ix r := by
  obtain ⟨⟨d1,d2,-⟩, -, u, v⟩ := h
  dsimp only at d1 d2 u v
  have hsum : ix p + ix r = ix q + ix s := by
    unfold ix
    rw [add_add_add_comm,add_add_add_comm (q.2.val*k),← add_mul,← add_mul,
      show p.2.val + r.2.val = q.2.val + s.2.val by omega]
    omega
  exact ⟨u,v,by omega⟩

lemma canR_ne {k m : ℕ} {p r q s : Fin k × Fin m} (h : CanR (p,r,q,s)) :
    p ≠ r ∧ p ≠ q ∧ p ≠ s ∧ r ≠ q ∧ r ≠ s ∧ q ≠ s := by
  obtain ⟨u,v,w⟩ := ordered h
  have ne (a b : Fin k × Fin m) (h : ix a < ix b) : a ≠ b := fun e => (ne_of_lt h) (congrArg ix e)
  exact ⟨ne _ _ (by omega),ne _ _ u,ne _ _ (by omega),(ne q r (by omega)).symm,(ne _ _ w).symm,ne _ _ v⟩

lemma bounds {k m : ℕ} {p r q s : Fin k × Fin m} (h : CanR (p,r,q,s))
    {x} (hx : x ∈ ({p,r,q,s} : Finset (Fin k × Fin m))) : ix p ≤ ix x ∧ ix x ≤ ix r := by
  obtain ⟨u,v,w⟩ := ordered h
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega

/-- A tuple of a rhombus whose diagonals are p r and q s with p before r and q before s. -/
lemma can_of {k m : ℕ} (p r q s : Fin k × Fin m) (hD : Dg p r q s) (h1 : ix p < ix r)
    (h2 : ix q < ix s) (hne : ix p ≠ ix q) :
    ∃ t, ∃ (_ : t ∈ univ.filter (CanR (k := k) (m := m))),
      ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin k × Fin m)) = {p, r, q, s} := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact ⟨(p, r, q, s), by simp [CanR, hD, h1, h2, h], rfl⟩
  · refine ⟨(q, s, p, r), by simp [CanR, dg_swap3 hD, h1, h2, h], ?_⟩
    ext x
    simp only [mem_insert, mem_singleton]
    tauto

lemma card_rh (k m : ℕ) :
    Nat.card {T : Finset (Fin k × Fin m) // IsRhombus T} =
      (univ.filter (CanR (k := k) (m := m))).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply card_bij (fun t _ => ({t.1, t.2.1, t.2.2.1, t.2.2.2} : Finset (Fin k × Fin m)))
  · rintro ⟨p, r, q, s⟩ ht
    rw [mem_filter] at ht
    obtain ⟨-, hc⟩ := ht
    obtain ⟨nr, nq, ns, nrq, nrs, nqs⟩ := canR_ne hc
    obtain ⟨⟨d1, d2, d3⟩, -⟩ := hc
    dsimp only at d1 d2 d3
    obtain ⟨s1, s2, s3⟩ := sides_int _ _ _ _ _ _ _ _ d1 d2 d3
    rw [mem_filter]
    refine ⟨mem_univ _, card_eq_four.2 ⟨p, r, q, s, nr, nq, ns, nrq, nrs, nqs, rfl⟩,
      p, by simp, q, by simp, r, by simp, s, by simp, nq, nr, ns, Ne.symm nrq, nqs, nrs,
      by unfold sqd; exact s1, by unfold sqd; exact s2, by unfold sqd; exact s3⟩
  · rintro ⟨p, r, q, s⟩ ht ⟨p', r', q', s'⟩ ht' h
    have hc := (mem_filter.mp ht).2
    have hc' := (mem_filter.mp ht').2
    dsimp only at h
    have hp : p' = p := ix_inj (le_antisymm
      (bounds hc' (by rw [← h]; simp : p ∈ _)).1 (bounds hc (by rw [h]; simp : p' ∈ _)).1)
    have hr : r' = r := ix_inj (le_antisymm
      (bounds hc (by rw [h]; simp : r' ∈ _)).2 (bounds hc' (by rw [← h]; simp : r ∈ _)).2)
    subst p' r'
    obtain ⟨a,b,c,d,e,-⟩ := canR_ne hc
    obtain ⟨-,b',c',d',e',-⟩ := canR_ne hc'
    have hz := congrArg (fun t => (t.erase p).erase r) h
    simp [a,b,c,d,e,b',c',d',e'] at hz
    have u := (ordered hc).2.1
    have v := (ordered hc').2.1
    have hq : q = q' := by
      have g : q ∈ ({q',s'} : Finset _) := by rw [← hz]; simp
      have g' : q' ∈ ({q,s} : Finset _) := by rw [hz]; simp
      simp only [mem_insert,mem_singleton] at g g'
      rcases g with h|h
      · exact h
      rcases g' with h'|h'
      · exact h'.symm
      rw [h] at u
      rw [h'] at v
      omega
    subst q'
    have e : s = s' := by
      have g : s ∈ ({q,s'} : Finset _) := by rw [← hz]; simp
      exact mem_singleton.mp ((mem_insert.mp g).resolve_left (ne_of_apply_ne ix u.ne'))
    rw [e]
  · intro T hT
    rw [mem_filter] at hT
    obtain ⟨-, hcard, p, hp, q, hq, r, hr, s, hs, npq, npr, nps, nqr, nqs, nrs, e1, e2, e3⟩ := hT
    unfold sqd at e1 e2 e3
    obtain ⟨d1, d2, d3⟩ := dg_int _ _ _ _ _ _ _ _ (ne_int npr) (ne_int nqs) e1 e2 e3
    have hD : Dg p r q s := ⟨d1, d2, d3⟩
    have hsub : ({p,r,q,s} : Finset (Fin k × Fin m)) ⊆ T := by
      intro x hx
      simp at hx
      rcases hx with rfl|rfl|rfl|rfl <;> assumption
    have hT4 : ({p, r, q, s} : Finset (Fin k × Fin m)) = T :=
      eq_of_subset_of_card_le hsub
        (by rw [hcard, card_eq_four.2 ⟨p, r, q, s, npr, npq, nps, Ne.symm nqr, nrs, nqs, rfl⟩])
    have ix_ne : ∀ a b : Fin k × Fin m, a ≠ b → ix a ≠ ix b := fun a b h e => h (ix_inj e)
    rw [← hT4]
    rcases Nat.lt_or_gt_of_ne (ix_ne p r npr) with h1 | h1 <;>
      rcases Nat.lt_or_gt_of_ne (ix_ne q s nqs) with h2 | h2
    · exact can_of p r q s hD h1 h2 (ix_ne p q npq)
    · obtain ⟨t,ht,e⟩ := can_of p r s q (dg_swap2 hD) h1 h2 (ix_ne p s nps)
      exact ⟨t,ht,by rw [e]; ext; simp; tauto⟩
    · obtain ⟨t,ht,e⟩ := can_of r p q s (dg_swap1 hD) h1 h2 (ix_ne r q nqr.symm)
      exact ⟨t,ht,by rw [e]; ext; simp; tauto⟩
    · obtain ⟨t,ht,e⟩ := can_of r p s q (dg_swap2 (dg_swap1 hD)) h1 h2 (ix_ne r s nrs)
      exact ⟨t,ht,by rw [e]; ext; simp; tauto⟩

def hs (m : ℕ) : ℕ := ∑ i ∈ range m, i / 2

lemma hs_succ (m : ℕ) : hs (m + 1) = hs m + m / 2 := sum_range_succ _ _

lemma hs_odd (j : ℕ) : hs (2 * j + 1) = j * j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, hs_succ, hs_succ, ih,
      show (2 * j + 1) / 2 = j by omega, show (2 * j + 1 + 1) / 2 = j + 1 by omega]
    ring

lemma hs_even (j : ℕ) : hs (2 * j + 1 + 1) = j * j + j := by
  rw [hs_succ, hs_odd, show (2 * j + 1) / 2 = j by omega]

-- Let (a,c) and (-b,d) be the diagonals, pointing down in index order.
-- Equal parity and 0 < d ≤ c leave only square sizes 1 and 2.
lemma smallDiag (a b c d u v : ℤ) (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2)
    (hc : d ≤ c) (hd : 0 < d) (hu : a + b = 2*u) (hv : c + d = 2*v)
    (he : a*b = c*d) : (a = b ∧ c = d ∧ (a = c ∨ a = -c)) := by
  have h : 0 < a * b := he.symm ▸ mul_pos (by omega) hd
  have := mul_pos_iff.mp h
  have h' : a = b := by omega
  have g : (a*b = 1 ∧ (a = 1 ∨ a = -1)) ∨ (a*b = 4 ∧ (a = 2 ∨ a = -2)) := by
    rw [← h']
    have : a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2 := by omega
    rcases this with h | h | h | h <;> norm_num [h]
  have h4 : c*d ≤ 4 := by omega
  have h2 : d < 3 := by nlinarith
  rcases (show d = 1 ∨ d = 2 by omega) with h | h <;> rw [h] at he <;> omega

abbrev P (n : ℕ) := Fin 3 × Fin (n+1)

def shape {n} (p r q s : P n) : Prop :=
  (p.1.val = 1 ∧ r.1.val = 1 ∧ q.1.val = 0 ∧ s.1.val = 2 ∧
    p.2.val < q.2.val ∧ q.2.val = s.2.val ∧ p.2.val + r.2.val = 2*q.2.val) ∨
  (p.1.val < r.1.val ∧ p.2.val + r.1.val = r.2.val + p.1.val ∧
    q.1.val = r.1.val ∧ s.1.val = p.1.val ∧ p.2.val = q.2.val ∧ r.2.val = s.2.val)

lemma forms {n} (p r q s : P n) (h : CanR (p,r,q,s)) : shape p r q s := by
  obtain ⟨h1,h2,h3⟩ := ordered h
  obtain ⟨⟨e,f,g⟩,-⟩ := h
  simp only [ix] at h1 h2 h3 e f g
  let a := (r.1 : ℤ) - p.1
  let b := (q.1 : ℤ) - s.1
  let c := (r.2 : ℤ) - p.2
  let d := (s.2 : ℤ) - q.2
  have he : a*b = c*d := by unfold a b c d; linear_combination -g
  unfold shape
  by_cases hd : 0 < d
  · have := smallDiag a b c d ((q.1 : ℤ)-p.1) ((s.2 : ℤ)-p.2)
      (by omega) (by omega) (by omega) hd (by omega) (by omega) he
    omega
  · rw [show d = 0 by omega,mul_zero,mul_eq_zero] at he
    omega

-- At bottom row i, the indices below i/2 are diamonds. The following
-- slots correspond to two possible unit squares and one larger square.
def caps (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (n+1)).sigma fun i => range (i/2 + (if 0 < i then 2 else 0) + (if 1 < i then 1 else 0))

def key {n} (p r q : P n) : Σ _ : ℕ, ℕ :=
  ⟨r.2, if p.1.val = r.1.val then q.2.val - p.2.val - 1 else
    r.2.val/2 + (if r.1.val = p.1.val+1 then p.1.val else 2)⟩

lemma caps_card (n : ℕ) : #(caps n) = hs (n+1) + 2*n + (n-1) := by
  simp only [caps,card_sigma,card_range,hs]
  induction n with
  | zero => decide
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ (fun i => i / 2) (n+1)]
    split_ifs <;> omega

set_option maxHeartbeats 3500000 in
theorem a_expand (n : ℕ) : a n = 1 * hs (n + 1) + (2 * (n + 1 - 1) + (1 * (n + 1 - 2) + 0)) := by
  rw [a,card_rh, show 1 * hs (n+1) + (2 * (n+1-1) + (1 * (n+1-2) + 0)) = #(caps n) by
    rw [caps_card]; omega]
  refine card_bij (fun z _ => key z.1 z.2.1 z.2.2.1) ?_ ?_ ?_
  · rintro ⟨p,r,q,s⟩ h
    have g := forms p r q s (mem_filter.mp h).2
    unfold shape at g
    simp only [key,caps,mem_sigma,mem_range]
    split_ifs <;> omega
  · rintro ⟨p,r,q,s⟩ h ⟨x,y,z,w⟩ k e
    have g := forms p r q s (mem_filter.mp h).2
    have f := forms x y z w (mem_filter.mp k).2
    have e1 := congrArg Sigma.fst e
    have e2 := congrArg (fun a : Σ _ : ℕ, ℕ => (a.2 : ℕ)) e
    simp only [key] at e1 e2
    simp only [Prod.ext_iff,Fin.ext_iff]
    unfold shape at g f
    split_ifs at e2 <;> omega
  · rintro ⟨i,j⟩ h
    simp only [caps,mem_sigma,mem_range] at h
    by_cases g : j < i/2
    · let p : P n := (1,⟨i-2*(j+1),by omega⟩)
      let r : P n := (1,⟨i,by omega⟩)
      let q : P n := (0,⟨i-(j+1),by omega⟩)
      let s : P n := (2,⟨i-(j+1),by omega⟩)
      refine ⟨(p,r,q,s),?_,?_⟩
      · simp [p,r,q,s,CanR,ix,Dg]
        omega
      · simp [p,r,q,key]
        omega
    · have hj : j ≤ i/2 + 2 := by split_ifs at h <;> omega
      let a := if j = i/2+1 then 1 else 0
      let d := if j = i/2+2 then 2 else 1
      have hd : d ≤ i ∧ a+d < 3 ∧ 0 < d := by
        unfold d a
        split_ifs at * <;> omega
      let p : P n := (⟨a,by omega⟩,⟨i-d,by omega⟩)
      let r : P n := (⟨a+d,by omega⟩,⟨i,by omega⟩)
      let q : P n := (r.1,p.2)
      let s : P n := (p.1,r.2)
      refine ⟨(p,r,q,s),?_,?_⟩
      · have ht : ((i-d : ℕ) : ℤ) = i - (d : ℤ) := Int.ofNat_sub hd.1
        simp [q,s,p,r,CanR,Dg,ix,ht]
        constructor
        · ring
        · omega
      · simp [p,r,q,key]
        unfold a d
        split_ifs at * <;> omega

/-- Barker's closed form for even n > 0. -/
theorem even_form : (∀ n : ℕ, 0 < n → Even n → (a n : ℚ) = ((n : ℚ) ^ 2 + 12 * (n : ℚ) - 4) / 4) := by
  intro n hn he
  obtain ⟨j, rfl⟩ := he
  rw [← two_mul,a_expand,hs_odd]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- Barker's closed form for odd n > 0. -/
theorem odd_form : (∀ n : ℕ, 0 < n → Odd n → (a n : ℚ) = ((n : ℚ) ^ 2 + 12 * (n : ℚ) - 5) / 4) := by
  intro n hn he
  obtain ⟨j, rfl⟩ := he
  rw [a_expand, hs_even]
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
  ring

/-- The values a(0..T), from the explicit count. -/
theorem small : a 0 = 0 ∧ a 1 = 2 ∧ a 2 = 6 ∧ a 3 = 10 ∧ a 4 = 15 ∧ a 5 = 20 ∧ a 6 = 26 ∧ a 7 = 32 ∧ a 8 = 39 ∧ a 9 = 46 ∧ a 10 = 54 ∧ a 11 = 62 ∧ a 12 = 71 := by
  simp only [a_expand]
  decide +kernel

/-- a(n) = 2 a(n-1) - 2 a(n-3) + a(n-4) for n ≥ 5. -/
theorem rec4 (n : ℕ) (hn : 5 ≤ n) : (a n : ℤ) = 2 * a (n - 1) - 2 * a (n - 3) + a (n - 4) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  change (a (p + 4) : ℤ) = 2 * a (p + 3) - 2 * a (p + 1) + a p
  simp only [a_expand]
  have h1 := hs_succ (p + 1)
  have h2 := hs_succ (p + 2)
  have h3 := hs_succ (p + 3)
  have h4 := hs_succ (p + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3 h4 ⊢
  omega

end OMA.S_oeis_a190091

open PowerSeries OMA.S_oeis_a190091 in
theorem OMA.solution : type_of% @OMA.S_oeis_a190091.main := by
  refine ⟨?_, even_form, odd_form⟩
  ring_nf
  ext n
  simp only [map_add, map_sub, ← map_ofNat C, coeff_mul_C,
    coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_mk]
  rcases Nat.lt_or_ge n 13 with h|h
  · interval_cases n <;> simp [small]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp (disch := omega) only [coeff_succ_mul_X, coeff_mk, if_neg, if_pos]
    rw [← show m+13-1=m+12 by rfl]
    linear_combination rec4 (m+13) (by omega)
