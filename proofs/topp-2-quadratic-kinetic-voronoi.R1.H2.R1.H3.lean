import OMAReductions.R_topp_2_quadratic_kinetic_voronoi_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: topp-2-quadratic-kinetic-voronoi.R1.H2.R1 by @qixingyiguan

-- Fix an ordering from one event. The determinants are alternating, so
-- this same polynomial detects every later event with the same label.
namespace KineticLabel

open OMA.S_topp_2_quadratic_kinetic_voronoi Finset Polynomial

private lemma or12 (a b c : Pt) : orient b a c = -orient a b c := by
  unfold orient
  ring

private lemma or23 (a b c : Pt) : orient a c b = -orient a b c := by
  unfold orient
  ring

private lemma ic12 (a b c d : Pt) : incircle b a c d = -incircle a b c d := by
  simp [incircle, Matrix.det_fin_three]
  ring

private lemma ic23 (a b c d : Pt) : incircle a c b d = -incircle a b c d := by
  simp [incircle, Matrix.det_fin_three]
  ring

private lemma ic34 (a b c d : Pt) : incircle a b d c = -incircle a b c d := by
  simp [incircle, Matrix.det_fin_three]
  ring

private lemma separate {n : ℕ} {i : Fin n} {s : Finset (Fin n)} {a : ℕ}
    (h : (insert i s).card = a + 1) (hs : s.card ≤ a) :
    i ∉ s ∧ s.card = a := by
  by_cases hi : i ∈ s
  · rw [card_insert_of_mem hi] at h
    omega
  · rw [card_insert_of_notMem hi] at h
    exact ⟨hi, by omega⟩

private noncomputable def siteDelta {n : ℕ} (M : Motion n) (i j : Fin n) (r : Fin 2) :
    ℝ[X] :=
  (C (M.a i r) + X * C (M.v i r)) - (C (M.a j r) + X * C (M.v j r))

private lemma siteDelta_eval {n : ℕ} (M : Motion n) (i j : Fin n) (r : Fin 2) (t : ℝ) :
    (siteDelta M i j r).eval t = M.pos i t r - M.pos j t r := by
  simp only [siteDelta, eval_sub, eval_add, eval_mul, eval_X, eval_C, Motion.pos,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]

private lemma siteDelta_deg {n : ℕ} (M : Motion n) (i j : Fin n) (r : Fin 2) :
    (siteDelta M i j r).natDegree ≤ 1 := by
  have h (a b : ℝ) : (C a + X * C b).natDegree ≤ 1 := by
    rw [natDegree_C_add]
    exact (natDegree_mul_C_le X b).trans natDegree_X.le
  exact natDegree_sub_le_of_le (h (M.a i r) (M.v i r)) (h (M.a j r) (M.v j r))

private lemma opoly {n : ℕ} (M : Motion n) (i j k : Fin n) :
    ∃ p : ℝ[X], p.natDegree ≤ 4 ∧ ∀ t, p.eval t = orient (M.pos i t) (M.pos j t) (M.pos k t) := by
  refine ⟨siteDelta M j i 0 * siteDelta M k i 1 - siteDelta M j i 1 * siteDelta M k i 0,
    ?_, ?_⟩
  · exact (natDegree_sub_le_of_le
      (natDegree_mul_le_of_le (siteDelta_deg M j i 0) (siteDelta_deg M k i 1))
      (natDegree_mul_le_of_le (siteDelta_deg M j i 1) (siteDelta_deg M k i 0))).trans
        (by decide)
  · intro t
    simp only [eval_sub, eval_mul, siteDelta_eval, orient]

private lemma ipoly {n : ℕ} (M : Motion n) (i j k l : Fin n) :
    ∃ p : ℝ[X], p.natDegree ≤ 4 ∧
      ∀ t, p.eval t = incircle (M.pos i t) (M.pos j t) (M.pos k t) (M.pos l t) := by
  let x (a : Fin n) := siteDelta M a l 0
  let y (a : Fin n) := siteDelta M a l 1
  let z (a : Fin n) := x a ^ 2 + y a ^ 2
  refine ⟨x i * y j * z k - x i * z j * y k - y i * x j * z k +
    y i * z j * x k + z i * x j * y k - z i * y j * x k, ?_, ?_⟩
  · have hx (a : Fin n) : (x a).natDegree ≤ 1 := siteDelta_deg M a l 0
    have hy (a : Fin n) : (y a).natDegree ≤ 1 := siteDelta_deg M a l 1
    have hz (a : Fin n) : (z a).natDegree ≤ 2 :=
      natDegree_add_le_of_le (natDegree_pow_le_of_le 2 (hx a)) (natDegree_pow_le_of_le 2 (hy a))
    have triple {p q r : ℝ[X]} {a b c : ℕ} (hp : p.natDegree ≤ a)
        (hq : q.natDegree ≤ b) (hr : r.natDegree ≤ c) : (p * q * r).natDegree ≤ a + b + c :=
      natDegree_mul_le_of_le (natDegree_mul_le_of_le hp hq) hr
    have h₁ := natDegree_sub_le_of_le (triple (hx i) (hy j) (hz k)) (triple (hx i) (hz j) (hy k))
    have h₂ := natDegree_sub_le_of_le h₁ (triple (hy i) (hx j) (hz k))
    have h₃ := natDegree_add_le_of_le h₂ (triple (hy i) (hz j) (hx k))
    have h₄ := natDegree_add_le_of_le h₃ (triple (hz i) (hx j) (hy k))
    exact natDegree_sub_le_of_le h₄ (triple (hz i) (hy j) (hx k))
  · intro t
    simp only [incircle, Matrix.det_fin_three, z, x, y, eval_sub, eval_add, eval_mul,
      eval_pow, siteDelta_eval]
    rfl

private theorem permOfCard {α : Type} [DecidableEq α] (s t : List α)
    (he : s.toFinset = t.toFinset) (hc : s.toFinset.card = s.length)
    (hl : s.length = t.length) : s.Perm t := by
  have nd (u : List α) (h : u.toFinset.card = u.length) : u.Nodup :=
    (Multiset.toFinset_card_eq_card_iff_nodup (m := (u : Multiset α))).mp h
  exact List.perm_of_nodup_nodup_toFinset_eq (nd s hc)
    (nd t (by rw [← he, hc, hl])) he

private theorem permZero {α : Type} (P : List α → Prop)
    (swap : ∀ (p : List α) (x y : α) (t : List α),
      P (p ++ x :: y :: t) ↔ P (p ++ y :: x :: t))
    {s t : List α} (h : s.Perm t) : P s ↔ P t := by
  suffices ∀ p : List α, P (p ++ s) ↔ P (p ++ t) from this []
  induction h with
  | nil => exact fun _ => Iff.rfl
  | cons x _ ih => exact fun p => by simpa using ih (p ++ [x])
  | swap x y t => exact fun p => swap p y x t
  | trans _ _ ih₁ ih₂ => exact fun p => (ih₁ p).trans (ih₂ p)

private theorem perm4 {n : ℕ} (F : Fin n → Pt) {i j k l a b c d : Fin n}
    (hs : ({i,j,k,l} : Finset (Fin n)) = {a,b,c,d})
    (hc : ({i,j,k,l} : Finset (Fin n)).card = 4)
    (hz : incircle (F a) (F b) (F c) (F d) = 0) :
    incircle (F i) (F j) (F k) (F l) = 0 := by
  let P : List (Fin n) → Prop
    | [w,x,y,z] => incircle (F w) (F x) (F y) (F z) = 0
    | _ => True
  have hp := permOfCard [i,j,k,l] [a,b,c,d] (by simpa using hs) (by simpa using hc) rfl
  refine (permZero P ?_ hp).mpr hz
  intro p x y t
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨a₁, _ | ⟨a₂, s⟩⟩⟩⟩⟩ <;>
    rcases t with _ | ⟨r, _ | ⟨q, _ | ⟨z, t'⟩⟩⟩ <;> simp [P]
  · rw [ic12, neg_eq_zero]
  · rw [ic23, neg_eq_zero]
  · rw [ic34, neg_eq_zero]

private theorem perm3 {n : ℕ} (F : Fin n → Pt) {i j k a b c : Fin n}
    (hs : ({i,j,k} : Finset (Fin n)) = {a,b,c})
    (hc : ({i,j,k} : Finset (Fin n)).card = 3)
    (hz : orient (F a) (F b) (F c) = 0) :
    orient (F i) (F j) (F k) = 0 := by
  let P : List (Fin n) → Prop
    | [x,y,z] => orient (F x) (F y) (F z) = 0
    | _ => True
  have hp := permOfCard [i,j,k] [a,b,c] (by simpa using hs) (by simpa using hc) rfl
  refine (permZero P ?_ hp).mpr hz
  intro p x y t
  rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨a₁, _ | ⟨a₂, s⟩⟩⟩⟩ <;>
    rcases t with _ | ⟨r, _ | ⟨q, t'⟩⟩ <;> simp [P]
  · rw [or12, neg_eq_zero]
  · rw [or23, neg_eq_zero]

private theorem certificate (n : ℕ) (M : Motion n) (hg : Generic M) (s : Finset (Fin n)) :
    ∃ p : ℝ[X], p.natDegree ≤ 4 ∧ Crosses (fun t => p.eval t) ∧
      ∀ t, Event M t s → p.eval t = 0 := by
  by_cases h : ∃ t, Event M t s
  · obtain ⟨_, he⟩ := h
    rcases he with ⟨hc, i, j, k, rfl, _⟩ | ⟨hc, i, j, k, l, rfl, _⟩
    · obtain ⟨hi, hj⟩ := separate hc card_le_two
      simp at hi
      obtain ⟨p, hp, ev⟩ := opoly M i j k
      refine ⟨p, hp, ?_, ?_⟩
      · simp only [ev]
        exact hg.2.1 i j k hi.1 hi.2 (card_pair_eq_two_iff.mp hj)
      · intro t ht
        rw [ev]
        rcases ht with ⟨_, a, b, c, hs, hz⟩ | ⟨h4, _⟩
        · exact perm3 (fun u => M.pos u t) hs hc hz
        · omega
    · obtain ⟨hi, hjk⟩ := separate hc card_le_three
      obtain ⟨hj, hk⟩ := separate hjk card_le_two
      simp at hi hj
      obtain ⟨p, hp, ev⟩ := ipoly M i j k l
      refine ⟨p, hp, ?_, ?_⟩
      · simp only [ev]
        exact hg.2.2.1 i j k l hi.1 hi.2.1 hi.2.2 hj.1 hj.2 (card_pair_eq_two_iff.mp hk)
      · intro t ht
        rw [ev]
        rcases ht with ⟨h3, _⟩ | ⟨_, a, b, c, d, hs, hz⟩
        · omega
        · exact perm4 (fun u => M.pos u t) hs hc hz
  · exact ⟨1, by simp, by simp [Crosses], fun t ht => (h ⟨t, ht⟩).elim⟩

end KineticLabel

theorem OMA.solution : OMA.R_topp_2_quadratic_kinetic_voronoi_R1_H2_R1.H3 :=
  KineticLabel.certificate
