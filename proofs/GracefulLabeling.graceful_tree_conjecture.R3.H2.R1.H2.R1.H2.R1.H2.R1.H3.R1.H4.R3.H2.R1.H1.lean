import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Generalized Stanton-Zarnke / Koh-Rogers-Tan alpha-tree fiber lift via strong induction.

open SimpleGraph

namespace OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1

lemma span_quotient {V W : Type} (T : SimpleGraph V) (tree : T.IsTree) (r : V → W)
    (onto : Function.Surjective r) :
    ∃ S : SimpleGraph W, S.IsTree ∧ ∀ i j, S.Adj i j →
      ∃ x y, T.Adj x y ∧ r x = i ∧ r y = j := by
  let Q : SimpleGraph W := {
    Adj := fun i j => i ≠ j ∧ ∃ x y, T.Adj x y ∧ r x = i ∧ r y = j
    symm := ⟨by
      rintro i j ⟨hne, x, y, hadj, hx, hy⟩
      exact ⟨hne.symm, y, x, hadj.symm, hy, hx⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have : Nonempty W := tree.connected.nonempty.map r
  have conn : Q.Connected := by
    constructor
    intro i j
    obtain ⟨a, rfl⟩ := onto i
    obtain ⟨b, rfl⟩ := onto j
    have walk : Relation.ReflTransGen T.Adj a b :=
      (reachable_iff_reflTransGen a b).mp (tree.connected.preconnected a b)
    induction walk with
    | refl => exact .rfl
    | @tail x y _ e ih =>
      by_cases he : r x = r y
      · rwa [← he]
      · exact ih.trans (SimpleGraph.Adj.reachable (show Q.Adj (r x) (r y) from ⟨he, x, y, e, rfl, rfl⟩))
  obtain ⟨S, hle, hst⟩ := conn.exists_isTree_le
  exact ⟨S, hst, fun i j e => (show Q.Adj i j from hle e).2⟩

lemma dist_mul_add (p a b k : ℕ) : Nat.dist (p * a + k) (p * b + k) = p * Nat.dist a b := by
  unfold Nat.dist
  by_cases h : a ≤ b
  · have h1 : p * a ≤ p * b := Nat.mul_le_mul_left p h
    have h0 : a - b = 0 := Nat.sub_eq_zero_of_le h
    have hp0 : p * a + k - (p * b + k) = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, hp0, Nat.zero_add, Nat.zero_add, Nat.add_sub_add_right, ← Nat.mul_sub]
  · have h1 : p * b ≤ p * a := Nat.mul_le_mul_left p (by omega)
    have h0 : b - a = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hp0 : p * b + k - (p * a + k) = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [h0, hp0, Nat.add_zero, Nat.add_zero, Nat.add_sub_add_right, ← Nat.mul_sub]

lemma dist_sub_left {m a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) :
    Nat.dist (m - a) (m - b) = Nat.dist a b := by
  unfold Nat.dist
  omega

lemma dist_of_add_right {a b d : ℕ} (h : b + d = a) : Nat.dist a b = d := by
  unfold Nat.dist
  omega

lemma dist_of_add_left {a b d : ℕ} (h : a + d = b) : Nat.dist a b = d := by
  unfold Nat.dist
  omega

lemma two_mul_div_sub (n q : ℕ) (hq : q < n) (h : (q + n) % 2 = 1) :
    2 * ((n - 1 - q) / 2) = n - 1 - q := by omega

lemma div_sub_lt (n q : ℕ) (hn : 1 ≤ n) : (n - 1 - q) / 2 < n := by omega

end OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1

theorem OMA.solution :
    OMA.R_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1.H1 := by
  classical
  intro V _ _ T _ hT hfac ih m
  rcases hfac with ⟨W, U, _, _, H, r, c, h, lam, hU, hbij, hh_inj, hh_lt, halpha, hcov, hfiber, hcross⟩
  let e : V ≃ W × U := Equiv.ofBijective (fun v => (r v, c v)) hbij
  have he_apply (v : V) : e v = (r v, c v) := rfl
  have hr_symm (w : W) (u : U) : r (e.symm (w, u)) = w := by
    have := e.apply_symm_apply (w, u)
    exact congrArg Prod.fst this
  have hc_symm (w : W) (u : U) : c (e.symm (w, u)) = u := by
    have := e.apply_symm_apply (w, u)
    exact congrArg Prod.snd this
  let p := Fintype.card U
  let n := Fintype.card W
  have hp : 2 ≤ p := hU
  have hcardV : Fintype.card V = n * p := by
    have := Fintype.card_congr e
    rw [Fintype.card_prod] at this
    exact this
  have hneV : Nonempty V := hT.connected.nonempty
  have hneU : Nonempty U := Fintype.card_pos_iff.mp (by omega)
  have hneW : Nonempty W := hneV.map r
  have hn : 1 ≤ n := Fintype.card_pos_iff.mpr hneW
  have hr_surj : Function.Surjective r := by
    intro w
    obtain ⟨u₀⟩ := hneU
    exact ⟨e.symm (w, u₀), hr_symm w u₀⟩
  obtain ⟨S, hS, hlift⟩ :=
    OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.span_quotient T hT r hr_surj
  have hlt : Fintype.card W < Fintype.card V := by
    rw [hcardV]
    change n < n * p
    nlinarith
  obtain ⟨g, hgi, hgb, hgc⟩ := ih S hS hlt
  have hSm : S.edgeFinset.card + 1 = n := hS.card_edgeFinset
  have hTm : m + 1 = Fintype.card V := hT.card_edgeFinset
  have hm_eq : m = n * p - 1 := by omega
  have hg_lt (w : W) : g w < n := by have := hgb w; omega
  have hg_surj : ∀ j < n, ∃ w : W, g w = j := by
    let b : W → Fin n := fun w => ⟨g w, hg_lt w⟩
    have hb : Function.Bijective b := (Fintype.bijective_iff_injective_and_card b).mpr
      ⟨fun _ _ hxy => hgi (congrArg Fin.val hxy), by rw [Fintype.card_fin]⟩
    intro j hj
    obtain ⟨w, hw⟩ := hb.2 ⟨j, hj⟩
    exact ⟨w, congrArg Fin.val hw⟩
  let f : V → ℕ := fun v =>
    if h (c v) ≤ lam then p * g (r v) + h (c v) else p * (n - 1 - g (r v)) + h (c v)
  have hf_mod (v : V) : f v % p = h (c v) := by
    dsimp [f]
    split_ifs <;> rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (hh_lt (c v))]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x y hxy
    have hcx : c x = c y := hh_inj (by rw [← hf_mod x, ← hf_mod y, hxy])
    have hgx : g (r x) = g (r y) := by
      dsimp [f] at hxy
      rw [hcx] at hxy
      split_ifs at hxy with hle
      · have : p * g (r x) = p * g (r y) := by omega
        exact Nat.eq_of_mul_eq_mul_left (by omega) this
      · have : p * (n - 1 - g (r x)) = p * (n - 1 - g (r y)) := by omega
        have hsub := Nat.eq_of_mul_eq_mul_left (by omega) this
        have hxlt := hg_lt (r x)
        have hylt := hg_lt (r y)
        omega
    have hrx : r x = r y := hgi hgx
    apply hbij.1
    exact Prod.ext hrx hcx
  · intro v
    have hgv := hg_lt (r v)
    have hcv := hh_lt (c v)
    have hnp : p * (n - 1) + (p - 1) = n * p - 1 := by
      cases hn' : n with
      | zero => omega
      | succ n' =>
        have hmul : (n' + 1) * p = p * n' + p := by ring
        simp only [Nat.add_sub_cancel]
        omega
    dsimp [f]
    split_ifs
    · have : p * g (r v) ≤ p * (n - 1) := Nat.mul_le_mul_left p (by omega)
      omega
    · have : p * (n - 1 - g (r v)) ≤ p * (n - 1) := Nat.mul_le_mul_left p (by omega)
      omega
  · intro d hd
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
    let q := d / p
    let s := d % p
    have hd_eq : p * q + s = d := Nat.div_add_mod d p
    have hs_lt : s < p := Nat.mod_lt d (by omega)
    have hq_lt : q < n := by
      have hdm' : d < n * p := by omega
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    by_cases hs0 : s = 0
    · have hq1 : 1 ≤ q := by nlinarith
      have hqmem : q ∈ Finset.Icc 1 S.edgeFinset.card := Finset.mem_Icc.mpr ⟨hq1, by omega⟩
      obtain ⟨i, j, hij, hdist⟩ := hgc q hqmem
      obtain ⟨x, y, hxy, hrx, hry⟩ := hlift i j hij
      have hrne : r x ≠ r y := by rw [hrx, hry]; exact hij.ne
      have hce : c x = c y := hcross x y hxy hrne
      refine ⟨x, y, hxy, ?_⟩
      dsimp [f]
      rw [hrx, hry, hce]
      split_ifs
      · rw [OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.dist_mul_add, hdist]
        omega
      · rw [OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.dist_mul_add,
            OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.dist_sub_left (by have := hg_lt i; omega) (by have := hg_lt j; omega),
            hdist]
        omega
    · have hs_pos : 1 ≤ s := by omega
      by_cases hpar : (q + n) % 2 = 0
      · let j := (n + q) / 2
        have hj2 : 2 * j = n + q := by omega
        have hj_lt : j < n := by omega
        obtain ⟨w, hw⟩ := hg_surj j hj_lt
        have hps_mem : p - s ∈ Finset.Icc 1 (Fintype.card U - 1) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨u₀, v₀, huv₀, hdist₀⟩ := hcov (p - s) hps_mem
        have ⟨u, v, huv, hu_le, hv_gt, hvu⟩ :
            ∃ u v, H.Adj u v ∧ h u ≤ lam ∧ lam < h v ∧ h v = h u + (p - s) := by
          rcases halpha u₀ v₀ huv₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨u₀, v₀, huv₀, h1, h2, ?_⟩
            unfold Nat.dist at hdist₀; omega
          · refine ⟨v₀, u₀, huv₀.symm, h1, h2, ?_⟩
            unfold Nat.dist at hdist₀; omega
        let x := e.symm (w, u)
        let y := e.symm (w, v)
        have hrx : r x = w := hr_symm w u
        have hry : r y = w := hr_symm w v
        have hcx : c x = u := hc_symm w u
        have hcy : c y = v := hc_symm w v
        have hTxy : T.Adj x y := (hfiber x y (by rw [hrx, hry])).mpr (by rw [hcx, hcy]; exact huv)
        refine ⟨x, y, hTxy, ?_⟩
        apply OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.dist_of_add_right
        have hfx : f x = p * j + h u := by dsimp [f]; rw [hrx, hcx, hw, if_pos hu_le]
        have hfy : f y = p * (n - 1 - j) + h v := by
          dsimp [f]; rw [hry, hcy, hw, if_neg (by omega)]
        rw [hfx, hfy, hvu, ← hd_eq]
        have h1 : n - 1 - j + q + 1 = j := by omega
        calc
          p * (n - 1 - j) + (h u + (p - s)) + (p * q + s)
              = p * (n - 1 - j + q) + h u + p := by
                  have : p * (n - 1 - j) + p * q = p * (n - 1 - j + q) := (Nat.mul_add ..).symm
                  omega
          _ = p * (n - 1 - j + q + 1) + h u := by rw [Nat.mul_succ]; omega
          _ = p * j + h u := by rw [h1]
      · let j := (n - 1 - q) / 2
        have hodd_qn : (q + n) % 2 = 1 := by omega
        have hj2 : 2 * j = n - 1 - q :=
          OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.two_mul_div_sub n q hq_lt hodd_qn
        have hj_lt : j < n :=
          OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.div_sub_lt n q hn
        obtain ⟨w, hw⟩ := hg_surj j hj_lt
        have hs_mem : s ∈ Finset.Icc 1 (Fintype.card U - 1) :=
          Finset.mem_Icc.mpr ⟨hs_pos, by omega⟩
        obtain ⟨u₀, v₀, huv₀, hdist₀⟩ := hcov s hs_mem
        have ⟨u, v, huv, hu_le, hv_gt, hvu⟩ :
            ∃ u v, H.Adj u v ∧ h u ≤ lam ∧ lam < h v ∧ h v = h u + s := by
          rcases halpha u₀ v₀ huv₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨u₀, v₀, huv₀, h1, h2, ?_⟩
            unfold Nat.dist at hdist₀; omega
          · refine ⟨v₀, u₀, huv₀.symm, h1, h2, ?_⟩
            unfold Nat.dist at hdist₀; omega
        let x := e.symm (w, u)
        let y := e.symm (w, v)
        have hrx : r x = w := hr_symm w u
        have hry : r y = w := hr_symm w v
        have hcx : c x = u := hc_symm w u
        have hcy : c y = v := hc_symm w v
        have hTxy : T.Adj x y := (hfiber x y (by rw [hrx, hry])).mpr (by rw [hcx, hcy]; exact huv)
        refine ⟨x, y, hTxy, ?_⟩
        apply OMA.P_GracefulLabeling_graceful_tree_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R3_H2_R1_H1.dist_of_add_left
        have hfx : f x = p * j + h u := by dsimp [f]; rw [hrx, hcx, hw, if_pos hu_le]
        have hfy : f y = p * (n - 1 - j) + h v := by
          dsimp [f]; rw [hry, hcy, hw, if_neg (by omega)]
        rw [hfx, hfy, hvu, ← hd_eq]
        have h1 : j + q = n - 1 - j := by omega
        calc
          p * j + h u + (p * q + s)
              = p * (j + q) + (h u + s) := by
                  have : p * j + p * q = p * (j + q) := (Nat.mul_add ..).symm
                  omega
          _ = p * (n - 1 - j) + (h u + s) := by rw [h1]
