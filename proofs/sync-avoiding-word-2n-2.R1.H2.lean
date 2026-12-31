import OMAReductions.R_sync_avoiding_word_2n_2_R1
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Order.Interval.Finset.Nat

-- Credit: @Qwert-ly

namespace SyncAvoidR1H2

private lemma act_nil {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [] p = p :=
  rfl

private lemma act_cons {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (w : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (a :: w) p =
      OMA.S_sync_avoiding_word_2n_2.act δ w (δ p a) :=
  rfl

private lemma act_append {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (u ++ v) p =
      OMA.S_sync_avoiding_word_2n_2.act δ v (OMA.S_sync_avoiding_word_2n_2.act δ u p) := by
  simp [OMA.S_sync_avoiding_word_2n_2.act, List.foldl_append]

private lemma act_singleton {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [a] p = δ p a :=
  rfl

private def img {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (w : List (Fin k)) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)

private lemma img_nil {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) : img δ [] S = S := by
  ext x
  simp [img, act_nil]

private lemma img_append {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (u v : List (Fin k)) (S : Finset (Fin n)) :
    img δ (u ++ v) S = img δ v (img δ u S) := by
  ext x
  simp only [img, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨OMA.S_sync_avoiding_word_2n_2.act δ u p, ⟨p, hp, rfl⟩, (act_append δ u v p).symm⟩
  · rintro ⟨y, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, act_append δ u v p⟩

private lemma img_cons {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (w : List (Fin k)) (S : Finset (Fin n)) :
    img δ (a :: w) S = img δ w (img δ [a] S) := by
  simpa using img_append δ [a] w S

private lemma img_mono {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (w : List (Fin k)) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    img δ w S ⊆ img δ w T :=
  Finset.image_subset_image hST

private lemma card_img_le {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (w : List (Fin k)) (S : Finset (Fin n)) :
    (img δ w S).card ≤ S.card :=
  Finset.card_image_le

private lemma injOn_of_card_img_eq {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (w : List (Fin k)) (S : Finset (Fin n)) (h : (img δ w S).card = S.card) :
    Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act δ w) (S : Set (Fin n)) :=
  Finset.card_image_iff.mp h

private lemma img_insert {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (w : List (Fin k)) (x : Fin n) (S : Finset (Fin n)) :
    img δ w (insert x S) = insert (OMA.S_sync_avoiding_word_2n_2.act δ w x) (img δ w S) :=
  Finset.image_insert _ _ _

private lemma img_singleton {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (w : List (Fin k)) (x : Fin n) :
    img δ w {x} = {OMA.S_sync_avoiding_word_2n_2.act δ w x} :=
  Finset.image_singleton _ _

private lemma act_fix_of_all_fix {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (p : Fin n) (hfix : ∀ a : Fin k, δ p a = p) (w : List (Fin k)) :
    OMA.S_sync_avoiding_word_2n_2.act δ w p = p := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    rw [act_cons, hfix a]
    exact ih

private lemma avoidable_of_strong_reset {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (hn : 2 ≤ n) (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ)
    (hreset : ∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w) (q : Fin n) :
    ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
  rcases hreset with ⟨wr, r, hr⟩
  by_cases hrq : r = q
  · subst hrq
    have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hne : (Finset.univ.erase r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ r)]
      omega
    rcases hne with ⟨r', hr'⟩
    have hr'ne : r' ≠ r := (Finset.mem_erase.mp hr').1
    rcases hstrong r r' with ⟨u, hu⟩
    refine ⟨wr ++ u, fun p => ?_⟩
    rw [act_append, hr p, hu]
    exact hr'ne
  · exact ⟨wr, fun p => by rw [hr p]; exact hrq⟩

private lemma exists_mover {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    ∃ a : Fin k, δ q a ≠ q := by
  by_contra h
  push Not at h
  rcases havoid with ⟨w, hw⟩
  exact hw q (act_fix_of_all_fix δ q h w)

private lemma avoid_ex_subset {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) :
    ∃ t : ℕ, ∃ w : List (Fin k), w.length = t ∧ q ∉ img δ w S := by
  rcases havoid with ⟨w, hw⟩
  refine ⟨w.length, w, rfl, fun hq => ?_⟩
  rcases Finset.mem_image.mp hq with ⟨p, _, hp⟩
  exact hw p hp

private noncomputable def cost {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) : ℕ := by
  classical
  exact Nat.find (avoid_ex_subset δ q havoid S)

private lemma cost_spec {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) :
    ∃ w : List (Fin k), w.length = cost δ q havoid S ∧ q ∉ img δ w S := by
  classical
  exact Nat.find_spec (avoid_ex_subset δ q havoid S)

private lemma cost_le_of_avoid {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) (w : List (Fin k)) (hw : q ∉ img δ w S) :
    cost δ q havoid S ≤ w.length := by
  classical
  exact Nat.find_min' (avoid_ex_subset δ q havoid S) ⟨w, rfl, hw⟩

private lemma cost_eq_zero_iff {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) :
    cost δ q havoid S = 0 ↔ q ∉ S := by
  constructor
  · intro h0
    rcases cost_spec δ q havoid S with ⟨w, hwlen, hwav⟩
    rw [h0] at hwlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero hwlen
    subst hw
    simpa [img_nil] using hwav
  · intro hnq
    have hle := cost_le_of_avoid δ q havoid S [] (by simpa [img_nil] using hnq)
    simp at hle
    exact hle

private lemma mem_of_cost_pos {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    {S : Finset (Fin n)} (hpos : 0 < cost δ q havoid S) :
    q ∈ S := by
  by_contra hnq
  have h0 := (cost_eq_zero_iff δ q havoid S).mpr hnq
  omega

private lemma cost_mono {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    {S T : Finset (Fin n)} (hST : S ⊆ T) :
    cost δ q havoid S ≤ cost δ q havoid T := by
  rcases cost_spec δ q havoid T with ⟨w, hwlen, hwav⟩
  have hle := cost_le_of_avoid δ q havoid S w (fun hq => hwav (img_mono δ w hST hq))
  omega

private lemma cost_le_add_img {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) (w : List (Fin k)) :
    cost δ q havoid S ≤ w.length + cost δ q havoid (img δ w S) := by
  rcases cost_spec δ q havoid (img δ w S) with ⟨u, hulen, huav⟩
  have hle := cost_le_of_avoid δ q havoid S (w ++ u) (by rwa [img_append])
  rw [List.length_append] at hle
  omega

private lemma cost_take_min {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) (w : List (Fin k)) (hwlen : w.length = cost δ q havoid S)
    (hwav : q ∉ img δ w S) (i : ℕ) (hi : i ≤ w.length) :
    cost δ q havoid (img δ (w.take i) S) = cost δ q havoid S - i := by
  have h1 : cost δ q havoid S ≤ (w.take i).length + cost δ q havoid (img δ (w.take i) S) :=
    cost_le_add_img δ q havoid S (w.take i)
  have h2 : cost δ q havoid (img δ (w.take i) S) ≤ (w.drop i).length := by
    refine cost_le_of_avoid δ q havoid (img δ (w.take i) S) (w.drop i) ?_
    rwa [← img_append, List.take_append_drop]
  rw [List.length_take] at h1
  rw [List.length_drop] at h2
  omega

private lemma dist_ex {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n) :
    ∃ t : ℕ, ∃ w : List (Fin k), w.length = t ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = q := by
  rcases hstrong p q with ⟨w, hw⟩
  exact ⟨w.length, w, rfl, hw⟩

private noncomputable def dist {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n) : ℕ := by
  classical
  exact Nat.find (dist_ex δ q hstrong p)

private lemma dist_spec {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n) :
    ∃ w : List (Fin k), w.length = dist δ q hstrong p ∧
      OMA.S_sync_avoiding_word_2n_2.act δ w p = q := by
  classical
  exact Nat.find_spec (dist_ex δ q hstrong p)

private lemma dist_le_of_path {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n) (w : List (Fin k))
    (hw : OMA.S_sync_avoiding_word_2n_2.act δ w p = q) :
    dist δ q hstrong p ≤ w.length := by
  classical
  exact Nat.find_min' (dist_ex δ q hstrong p) ⟨w, rfl, hw⟩

private lemma dist_eq_zero_iff {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n) :
    dist δ q hstrong p = 0 ↔ p = q := by
  constructor
  · intro h0
    rcases dist_spec δ q hstrong p with ⟨w, hwlen, hwp⟩
    rw [h0] at hwlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero hwlen
    subst hw
    simpa [act_nil] using hwp
  · intro hpq
    rw [hpq]
    have hle := dist_le_of_path δ q hstrong q [] rfl
    simp at hle
    exact hle

private lemma dist_le_add_act {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n) (w : List (Fin k)) :
    dist δ q hstrong p ≤ w.length + dist δ q hstrong (OMA.S_sync_avoiding_word_2n_2.act δ w p) := by
  rcases dist_spec δ q hstrong (OMA.S_sync_avoiding_word_2n_2.act δ w p) with ⟨u, hulen, hup⟩
  have hle := dist_le_of_path δ q hstrong p (w ++ u) (by rw [act_append, hup])
  rw [List.length_append] at hle
  omega

private lemma exists_dist_pred {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n)
    (hpos : 0 < dist δ q hstrong p) :
    ∃ a : Fin k, dist δ q hstrong (δ p a) = dist δ q hstrong p - 1 := by
  rcases dist_spec δ q hstrong p with ⟨w, hwlen, hwp⟩
  cases w with
  | nil => simp at hwlen; omega
  | cons a ws =>
    refine ⟨a, ?_⟩
    have h1 : dist δ q hstrong (δ p a) ≤ ws.length :=
      dist_le_of_path δ q hstrong (δ p a) ws hwp
    have h2 : dist δ q hstrong p ≤ 1 + dist δ q hstrong (δ p a) := by
      simpa [act_singleton] using dist_le_add_act δ q hstrong p [a]
    simp only [List.length_cons] at hwlen
    omega

private lemma exists_point_at_dist_le {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (q : Fin n) (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ) (p : Fin n)
    (d : ℕ) (hd : d ≤ dist δ q hstrong p) :
    ∃ x : Fin n, dist δ q hstrong x = d := by
  rcases dist_spec δ q hstrong p with ⟨w, hwlen, hwp⟩
  let j := dist δ q hstrong p - d
  refine ⟨OMA.S_sync_avoiding_word_2n_2.act δ (w.take j) p, ?_⟩
  have h1 := dist_le_add_act δ q hstrong p (w.take j)
  have h2 : dist δ q hstrong (OMA.S_sync_avoiding_word_2n_2.act δ (w.take j) p) ≤ (w.drop j).length := by
    refine dist_le_of_path δ q hstrong _ (w.drop j) ?_
    rwa [← act_append, List.take_append_drop]
  rw [List.length_take] at h1
  rw [List.length_drop] at h2
  omega

private noncomputable def ball {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (B : Finset (Fin n)) (j : ℕ) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun x =>
    ∃ p ∈ B, ∃ w : List (Fin k), w.length ≤ j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x)

private lemma mem_ball_iff {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (B : Finset (Fin n)) (j : ℕ) (x : Fin n) :
    x ∈ ball δ B j ↔
      ∃ p ∈ B, ∃ w : List (Fin k), w.length ≤ j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x := by
  classical
  simp [ball]

private lemma ball_zero {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (B : Finset (Fin n)) : ball δ B 0 = B := by
  ext x
  rw [mem_ball_iff]
  constructor
  · rintro ⟨p, hp, w, hw, rfl⟩
    have hwnil : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw)
    subst hwnil
    exact hp
  · intro hx
    exact ⟨x, hx, [], le_rfl, rfl⟩

private lemma ball_mono {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (B : Finset (Fin n)) {i j : ℕ} (hij : i ≤ j) : ball δ B i ⊆ ball δ B j := by
  intro x hx
  rw [mem_ball_iff] at hx ⊢
  rcases hx with ⟨p, hp, w, hw, rfl⟩
  exact ⟨p, hp, w, le_trans hw hij, rfl⟩

private lemma ball_subset_mono {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    {B₁ B₂ : Finset (Fin n)} (hB : B₁ ⊆ B₂) (j : ℕ) : ball δ B₁ j ⊆ ball δ B₂ j := by
  intro x hx
  rw [mem_ball_iff] at hx ⊢
  rcases hx with ⟨p, hp, w, hw, rfl⟩
  exact ⟨p, hB hp, w, hw, rfl⟩

private lemma ball_growth {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ)
    (B : Finset (Fin n)) (hB : B.Nonempty) (j : ℕ) :
    min n (B.card + j) ≤ (ball δ B j).card := by
  induction j with
  | zero =>
    rw [ball_zero]
    exact min_le_right _ _
  | succ j ih =>
    by_cases hfull : (ball δ B j).card = n
    · have hsub := Finset.card_le_card (ball_mono δ B (Nat.le_succ j))
      simp only [Nat.succ_eq_add_one] at hsub ⊢
      omega
    · have hlt : (ball δ B j).card < (Finset.univ : Finset (Fin n)).card := by
        have hle : (ball δ B j).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
        omega
      have hex_out : ∃ t : Fin n, t ∉ ball δ B j := by
        have hne : (Finset.univ \ ball δ B j).Nonempty := by
          rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
          omega
        rcases hne with ⟨t, ht⟩
        exact ⟨t, (Finset.mem_sdiff.mp ht).2⟩
      rcases hB with ⟨p0, hp0⟩
      rcases hex_out with ⟨t, ht⟩
      rcases hstrong p0 t with ⟨w, hw⟩
      have hp0_in : p0 ∈ ball δ B j := by
        rw [mem_ball_iff]
        exact ⟨p0, hp0, [], Nat.zero_le j, rfl⟩
      have hex_edge : ∃ x ∈ ball δ B j, ∃ c : Fin k, δ x c ∉ ball δ B j := by
        have hgen : ∀ (u : List (Fin k)) (x : Fin n),
            x ∈ ball δ B j → OMA.S_sync_avoiding_word_2n_2.act δ u x ∉ ball δ B j →
            ∃ y ∈ ball δ B j, ∃ c : Fin k, δ y c ∉ ball δ B j := by
          intro u
          induction u with
          | nil => intro x hx hnx; exact False.elim (hnx hx)
          | cons c us ihu =>
            intro x hx hnx
            by_cases hxc : δ x c ∈ ball δ B j
            · exact ihu (δ x c) hxc hnx
            · exact ⟨x, hx, c, hxc⟩
        exact hgen w p0 hp0_in (by rwa [hw])
      rcases hex_edge with ⟨x, hx, c, hxc⟩
      have hxc_in : δ x c ∈ ball δ B (j + 1) := by
        rw [mem_ball_iff] at hx ⊢
        rcases hx with ⟨p, hp, u, hu, rfl⟩
        refine ⟨p, hp, u ++ [c], ?_, by rw [act_append, act_singleton]⟩
        simp only [List.length_append, List.length_singleton]
        omega
      have hssub : ball δ B j ⊂ ball δ B (j + 1) :=
        Finset.ssubset_iff_of_subset (ball_mono δ B (Nat.le_succ j)) |>.mpr ⟨δ x c, hxc_in, hxc⟩
      have hlt_card : (ball δ B j).card < (ball δ B (j + 1)).card :=
        Finset.card_lt_card hssub
      omega

private lemma exists_word_exit {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ)
    (B X : Finset (Fin n)) (hB : B.Nonempty) (hXn : X.card < n) :
    ∃ p ∈ B, ∃ w : List (Fin k), w.length ≤ X.card - B.card + 1 ∧
      OMA.S_sync_avoiding_word_2n_2.act δ w p ∉ X := by
  by_contra hno
  push Not at hno
  have hsub : ball δ B (X.card - B.card + 1) ⊆ X := by
    intro y hy
    rw [mem_ball_iff] at hy
    rcases hy with ⟨p, hp, w, hw, rfl⟩
    exact hno p hp w hw
  have h1 := ball_growth δ hstrong B hB (X.card - B.card + 1)
  have h2 := Finset.card_le_card hsub
  omega

private noncomputable def commonFiber {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (q : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p : Fin n => ∀ a : Fin k, δ q a ≠ q → δ p a = q)

private lemma pair_avoid_bound {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (P : Finset (Fin n)) (hP : P.card ≤ 2) :
    cost δ q havoid P ≤ (commonFiber δ q).card + 1 := by
  classical
  let t := cost δ q havoid P
  rcases cost_spec δ q havoid P with ⟨w, hwlen, hwav⟩
  by_cases ht1 : t ≤ 1
  · omega
  · have ht2 : 2 ≤ t := by omega
    rcases exists_mover δ q havoid with ⟨a0, ha0⟩
    have hstep : ∀ i : Fin (t - 1),
        ∃ r : Fin n, r ∈ commonFiber δ q ∧ img δ (w.take i.val) P = {q, r} := by
      intro i
      let Pi := img δ (w.take i.val) P
      have hlen_i : (w.take i.val).length = i.val := by
        rw [List.length_take]
        omega
      have hcost_i : cost δ q havoid Pi = t - i.val :=
        cost_take_min δ q havoid P w hwlen hwav i.val (by omega)
      have hq_in : q ∈ Pi := mem_of_cost_pos δ q havoid (by omega)
      have hex_other : ∃ r ∈ Pi, r ≠ q := by
        by_contra hno
        push Not at hno
        have hav : q ∉ img δ [a0] Pi := by
          intro hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, hxa⟩
          rw [act_singleton, hno x hx] at hxa
          exact ha0 hxa
        have hle := cost_le_of_avoid δ q havoid Pi [a0] hav
        simp at hle
        omega
      rcases hex_other with ⟨r, hr_in, hr_ne⟩
      have hPi_sub : {q, r} ⊆ Pi := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hq_in
        · rw [Finset.mem_singleton.mp hx]; exact hr_in
      have hpair_card : ({q, r} : Finset (Fin n)).card = 2 := Finset.card_pair hr_ne.symm
      have hPi_card : Pi.card ≤ 2 := le_trans (card_img_le δ _ P) hP
      have hPi_eq : Pi = {q, r} :=
        (Finset.eq_of_subset_of_card_le hPi_sub (by omega)).symm
      have hrE : r ∈ commonFiber δ q := by
        simp only [commonFiber, Finset.mem_filter, Finset.mem_univ, true_and]
        intro a ha
        by_contra hne
        have hav : q ∉ img δ [a] Pi := by
          intro hq
          rcases Finset.mem_image.mp hq with ⟨x, hx, hxa⟩
          rw [hPi_eq, Finset.mem_insert, Finset.mem_singleton] at hx
          rw [act_singleton] at hxa
          rcases hx with rfl | rfl
          · exact ha hxa
          · exact hne hxa
        have hle := cost_le_of_avoid δ q havoid Pi [a] hav
        simp at hle
        omega
      exact ⟨r, hrE, hPi_eq⟩
    let f : Fin (t - 1) → {r : Fin n // r ∈ commonFiber δ q} :=
      fun i => ⟨Classical.choose (hstep i), (Classical.choose_spec (hstep i)).1⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have hval : Classical.choose (hstep i) = Classical.choose (hstep j) :=
        congrArg Subtype.val hij
      have hPij : img δ (w.take i.val) P = img δ (w.take j.val) P := by
        rw [(Classical.choose_spec (hstep i)).2, (Classical.choose_spec (hstep j)).2, hval]
      have hci := cost_take_min δ q havoid P w hwlen hwav i.val (by omega)
      have hcj := cost_take_min δ q havoid P w hwlen hwav j.val (by omega)
      rw [hPij] at hci
      exact Fin.ext (by omega)
    have hcard_le : Fintype.card (Fin (t - 1)) ≤ Fintype.card {r : Fin n // r ∈ commonFiber δ q} :=
      Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard_le
    omega

private lemma pair_ge_two_mem_commonFiber {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (P : Finset (Fin n)) (hP2 : P.card = 2) (hge : 2 ≤ cost δ q havoid P) :
    ∃ p ∈ commonFiber δ q, P = {q, p} := by
  classical
  have hqP : q ∈ P := mem_of_cost_pos δ q havoid (by omega)
  have hne : (P.erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hqP]
    omega
  rcases hne with ⟨p, hp⟩
  have hpq : p ≠ q := (Finset.mem_erase.mp hp).1
  have hpP : p ∈ P := (Finset.mem_erase.mp hp).2
  have hPeq : P = {q, p} := by
    have hsub : {q, p} ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hqP
      · rw [Finset.mem_singleton.mp hx]; exact hpP
    have hc : ({q, p} : Finset (Fin n)).card = 2 := Finset.card_pair hpq.symm
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hpE : p ∈ commonFiber δ q := by
    simp only [commonFiber, Finset.mem_filter, Finset.mem_univ, true_and]
    intro a ha
    by_contra hne_a
    have hav : q ∉ img δ [a] P := by
      intro hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, hxa⟩
      rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [act_singleton] at hxa
      rcases hx with rfl | rfl
      · exact ha hxa
      · exact hne_a hxa
    have hle := cost_le_of_avoid δ q havoid P [a] hav
    simp at hle
    omega
  exact ⟨p, hpE, hPeq⟩

private noncomputable def maxPair {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) : ℕ := by
  classical
  exact (Finset.univ.filter (fun P : Finset (Fin n) => P.card = 2)).sup (cost δ q havoid)

private lemma cost_le_maxPair {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hn : 2 ≤ n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (P : Finset (Fin n)) (hP : P.card ≤ 2) :
    cost δ q havoid P ≤ maxPair δ q havoid := by
  classical
  have hex : ∃ Q : Finset (Fin n), P ⊆ Q ∧ Q.card = 2 :=
    Finset.exists_superset_card_eq hP (by simpa [Fintype.card_fin] using hn)
  rcases hex with ⟨Q, hPQ, hQ2⟩
  have hQmem : Q ∈ Finset.univ.filter (fun R : Finset (Fin n) => R.card = 2) := by
    simp [hQ2]
  exact le_trans (cost_mono δ q havoid hPQ) (Finset.le_sup (f := cost δ q havoid) hQmem)

private lemma exists_maxPair {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hn : 2 ≤ n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    ∃ P : Finset (Fin n), P.card = 2 ∧ cost δ q havoid P = maxPair δ q havoid := by
  classical
  have hne : (Finset.univ.filter (fun R : Finset (Fin n) => R.card = 2)).Nonempty := by
    have h2le : 2 ≤ (Finset.univ : Finset (Fin n)).card := by
      simpa [Finset.card_univ, Fintype.card_fin] using hn
    rcases Finset.exists_subset_card_eq h2le with ⟨P, _, hP2⟩
    exact ⟨P, by simp [hP2]⟩
  rcases Finset.exists_mem_eq_sup _ hne (cost δ q havoid) with ⟨P, hPmem, hPeq⟩
  exact ⟨P, (Finset.mem_filter.mp hPmem).2, hPeq.symm⟩

private lemma maxPair_le_commonFiber_succ {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n) (hn : 2 ≤ n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    maxPair δ q havoid ≤ (commonFiber δ q).card + 1 := by
  rcases exists_maxPair δ q hn havoid with ⟨P, hP2, hPeq⟩
  rw [← hPeq]
  exact pair_avoid_bound δ q havoid P (by omega)

private lemma maxPair_pos {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hn : 2 ≤ n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    1 ≤ maxPair δ q havoid := by
  have hne : (Finset.univ.erase q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ q),
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases hne with ⟨p, hp⟩
  have h1 : 1 ≤ cost δ q havoid {q, p} := by
    by_contra h0
    have hqout := (cost_eq_zero_iff δ q havoid {q, p}).mp (by omega)
    exact hqout (Finset.mem_insert_self q _)
  have h2 := cost_le_maxPair δ q hn havoid {q, p} Finset.card_le_two
  omega

private lemma cost_P0_ge {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hn : 2 ≤ n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (b : Fin k) (hb : δ q b ≠ q) :
    maxPair δ q havoid - 1 ≤ cost δ q havoid {q, δ q b} := by
  by_cases hh : maxPair δ q havoid ≤ 1
  · omega
  · rcases exists_maxPair δ q hn havoid with ⟨P, hP2, hPeq⟩
    rcases pair_ge_two_mem_commonFiber δ q havoid P hP2 (by omega) with ⟨p, hpE, rfl⟩
    have hpb : δ p b = q := (Finset.mem_filter.mp hpE).2 b hb
    have himg : img δ [b] {q, p} = {q, δ q b} := by
      rw [img_insert, img_singleton, act_singleton, act_singleton, hpb]
      ext x
      simp [or_comm]
    have hle := cost_le_add_img δ q havoid {q, p} [b]
    rw [himg] at hle
    simp only [List.length_singleton] at hle
    omega

/- A word transports the basis vector of each source to the basis vector
of its endpoint. With this representation a letter acts by one linear map,
and an uncompressed image is exactly its indicator vector. -/
section
open OMA.S_sync_avoiding_word_2n_2
variable {n k : ℕ} (δ : Aut n k)

private noncomputable def row (S : Finset (Fin n)) (w : List (Fin k)) :=
  ∑ p ∈ S, Pi.basisFun ℚ (Fin n) (act δ w p)

private noncomputable def transfer (a : Fin k) :=
  (Pi.basisFun ℚ (Fin n)).constr ℚ (fun i => Pi.basisFun ℚ (Fin n) (δ i a))

private lemma transfer_row (a : Fin k) (S : Finset (Fin n)) (w : List (Fin k)) :
    transfer δ a (row δ S w) = row δ S (w ++ [a]) := by
  simp only [row,transfer,map_sum,Module.Basis.constr_basis,act_append,act_singleton]

private noncomputable def indic (S : Finset (Fin n)) :=
  ∑ p ∈ S, Pi.basisFun ℚ (Fin n) p

private lemma indic_eval (S : Finset (Fin n)) (x : Fin n) :
    indic S x = if x ∈ S then 1 else 0 := by
  simp [indic,Finset.sum_apply,Pi.single_apply]

private lemma row_indic (S : Finset (Fin n)) (w : List (Fin k))
    (h : (img δ w S).card = S.card) : row δ S w = indic (img δ w S) := by
  unfold indic img
  exact (Finset.sum_image (f := Pi.basisFun ℚ (Fin n)) (Finset.card_image_iff.mp h)).symm

private lemma row_span_finrank_bound (S : Finset (Fin n)) (hS_pos : 0 < S.card)
    (H : Submodule ℚ (Fin n → ℚ)) (w_out : List (Fin k)) (hout : row δ S w_out ∉ H)
    (t : ℕ) (hHt : ∀ w : List (Fin k), w.length ≤ t → row δ S w ∈ H) :
    t + 1 ≤ Module.finrank ℚ H := by
  classical
  let T := transfer δ
  let row := row δ S
  have hTrow (w : List (Fin k)) (a : Fin k) : T a (row w) = row (w ++ [a]) :=
    transfer_row δ a S w

  let L : ℕ → Submodule ℚ (Fin n → ℚ) :=
    fun i => Submodule.span ℚ { v : Fin n → ℚ | ∃ w : List (Fin k), w.length ≤ i ∧ v = row w }
  have hL_mono : ∀ i j : ℕ, i ≤ j → L i ≤ L j := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro v ⟨w, hw, rfl⟩
    exact ⟨w, le_trans hw hij, rfl⟩
  have hL_le_H : L t ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨w, hw, rfl⟩
    exact hHt w hw
  have hL0 : 1 ≤ Module.finrank ℚ (L 0) := by
    obtain ⟨p,hp⟩ := Finset.card_pos.mp hS_pos
    apply Module.finrank_pos_iff_exists_ne_zero.mpr
    refine ⟨⟨row [],Submodule.subset_span ⟨[],le_rfl,rfl⟩⟩,?_⟩
    intro he
    have h : indic S = 0 := congrArg Subtype.val he
    simpa [indic_eval,hp] using congrFun h p
  have hstrict : ∀ i : ℕ, i < t → L i < L (i + 1) := by
    intro i hi
    apply lt_of_le_of_ne (hL_mono i (i + 1) (Nat.le_succ i))
    intro heq
    have hinv : ∀ a : Fin k, Submodule.map (T a) (L i) ≤ L i := by
      intro a
      have hstep : Submodule.map (T a) (L i) ≤ L (i + 1) := by
        rw [Submodule.map_le_iff_le_comap]
        refine Submodule.span_le.mpr ?_
        rintro v ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, hTrow w a]
        refine Submodule.subset_span ⟨w ++ [a], ?_, rfl⟩
        simp only [List.length_append, List.length_singleton]
        omega
      rwa [← heq] at hstep
    have hall : ∀ u : List (Fin k), row u ∈ L i := by
      intro u
      induction u using List.reverseRecOn with
      | nil => exact Submodule.subset_span ⟨[], Nat.zero_le i, rfl⟩
      | append_singleton u a ih =>
        rw [← hTrow u a]
        exact hinv a (Submodule.mem_map_of_mem ih)
    exact hout (hL_le_H (hL_mono i t (le_of_lt hi) (hall w_out)))
  have hgrow : ∀ i : ℕ, i ≤ t → i + 1 ≤ Module.finrank ℚ (L i) := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hfl := Submodule.finrank_lt_finrank_of_lt (hstrict i (by omega))
      have hprev := ih (by omega)
      omega
  exact le_trans (hgrow t le_rfl) (Submodule.finrank_mono hL_le_H)

/- Until a triple loses a point or misses the target, all its rows
lie on the same hyperplane. Intersect with any known span as well. -/
private lemma triple_capacity (q : Fin n)
    (havoid : ∃ w, ∀ p, act δ w p ≠ q)
    (S : Finset (Fin n)) (hs : S.card = 3) (t : ℕ)
    (H : Submodule ℚ (Fin n → ℚ))
    (stay : ∀ w : List (Fin k), w.length ≤ t → (img δ w S).card = 3 ∧
      q ∈ img δ w S ∧ indic (img δ w S) ∈ H) :
    t + 1 ≤ Module.finrank ℚ H ∧ t + 1 < n := by
  let Heq : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = 3 * v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv]; ring }
  obtain ⟨w,hw⟩ := havoid
  have out : row δ S w ∉ H ⊓ Heq := by
    intro h
    have hq : row δ S w q = 0 := by
      simp [row,Finset.sum_apply,Pi.single_apply,hw,fun p => (hw p).symm]
    have eq : ∑ j, row δ S w j = 3 * row δ S w q := h.2
    rw [hq,mul_zero] at eq
    unfold row at eq
    simp only [Finset.sum_apply] at eq
    rw [Finset.sum_comm] at eq
    simp [Pi.single_apply,hs] at eq
  have bound := row_span_finrank_bound δ S (by omega) (H ⊓ Heq) w out t (by
    intro u hu
    obtain ⟨hc,hq,hm⟩ := stay u hu
    rw [row_indic δ S u (hc.trans hs.symm)]
    refine ⟨hm,?_⟩
    change ∑ j, indic (img δ u S) j = 3 * indic (img δ u S) q
    simp [indic_eval,hq,hc])
  refine ⟨bound.trans (Submodule.finrank_mono inf_le_left),bound.trans_lt ?_⟩
  have hlt : H ⊓ Heq < ⊤ := lt_top_iff_ne_top.mpr fun h => out (by rw [h];trivial)
  simpa [finrank_top,Module.finrank_fin_fun] using Submodule.finrank_lt_finrank_of_lt hlt

end

private lemma triple_cost_le {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (hn : 3 ≤ n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (S : Finset (Fin n)) (hS : S.card ≤ 3) :
    cost δ q havoid S ≤ n - 1 + maxPair δ q havoid := by
  classical
  by_cases hS2 : S.card ≤ 2
  · have h2 := cost_le_maxPair δ q (by omega) havoid S hS2
    omega
  · have hS3 : S.card = 3 := by omega
    have hcomp : ∃ w : List (Fin k), w.length ≤ n - 1 ∧
        (q ∉ img δ w S ∨ (img δ w S).card < 3) := by
      by_contra hno
      push Not at hno
      have h := triple_capacity δ q havoid S hS3 (n-1) ⊤ (by
        intro w hw
        obtain ⟨hq,hc⟩ := hno w hw
        have := card_img_le δ w S
        exact ⟨by omega,hq,Submodule.mem_top⟩)
      omega
    rcases hcomp with ⟨w, hwlen, hqout | hlt⟩
    · have hle := cost_le_of_avoid δ q havoid S w hqout
      omega
    · have h1 := cost_le_add_img δ q havoid S w
      have h2 := cost_le_maxPair δ q (by omega) havoid (img δ w S) (by omega)
      omega

private lemma triple_family_span_bound {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (T : Finset (Fin n)) (hT : T.card = 3)
    (F : Finset (Finset (Fin n))) (hF : ∀ X ∈ F, X.card = 3 ∧ q ∈ X)
    (t : ℕ) (hstay : ∀ w : List (Fin k), w.length ≤ t → img δ w T ∈ F) :
    t + 1 ≤ F.card := by
  classical
  let H := Submodule.span ℚ (↑(F.image indic) : Set (Fin n → ℚ))
  have bound := (triple_capacity δ q havoid T hT t H (by
    intro w hw
    obtain ⟨hc,hq⟩ := hF _ (hstay w hw)
    exact ⟨hc,hq,Submodule.subset_span (Finset.mem_image_of_mem indic (hstay w hw))⟩)).1
  have hfin : Module.finrank ℚ H ≤ (F.image indic).card := by
    simpa [H] using finrank_span_le_card (↑(F.image indic) : Set (Fin n → ℚ))
  exact bound.trans (hfin.trans Finset.card_image_le)

private lemma quad_exists_proper_subset {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (hn : 4 ≤ n)
    (hreset : ∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w)
    (a : Fin k) (ha4 : (Finset.univ.image (fun p : Fin n => δ p a)).card = 4) :
    ∃ w : List (Fin k), w.length ≤ n - 3 ∧
      (img δ (w ++ [a]) (Finset.univ.image (fun p : Fin n => δ p a))).card ≤ 3 := by
  classical
  let S := Finset.univ.image (fun p : Fin n => δ p a)
  have hS4 : S.card = 4 := ha4
  let T := transfer δ a
  have hRank : 4 ≤ Module.finrank ℚ (LinearMap.range T) := by
    let v : S → Fin n → ℚ := fun s => Pi.basisFun ℚ (Fin n) s.val
    have ind : LinearIndependent ℚ v :=
      (Pi.basisFun ℚ (Fin n)).linearIndependent.comp _ Subtype.val_injective
    have h : Submodule.span ℚ (Set.range v) ≤ LinearMap.range T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨s,rfl⟩
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp s.property
      refine ⟨Pi.basisFun ℚ (Fin n) i,?_⟩
      simp only [T,transfer,Module.Basis.constr_basis,v,hi]
    simpa only [finrank_span_eq_card ind,Fintype.card_coe,hS4] using Submodule.finrank_mono h
  by_contra bad
  push Not at bad
  have short (w) (hw : List.length w ≤ n-3) : T (row δ S w) = indic S := by
    have sub : img δ (w++[a]) S ⊆ S := by
      intro x hx
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hx
      rw [act_append,act_singleton]
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    have big : 3 < (img δ (w++[a]) S).card := bad w hw
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    rw [show T = transfer δ a from rfl,transfer_row,row_indic _ _ _ (by rw [eq]),eq]
  -- The kernel and one initial row contain all the short rows.
  let H := LinearMap.ker T ⊔ Submodule.span ℚ {row δ S []}
  have init := short [] (Nat.zero_le _)
  have ne : row δ S [] ∉ LinearMap.ker T := by
    rw [LinearMap.mem_ker,init]
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    intro h
    simpa [indic_eval,hi] using congrFun h i
  have dim := Submodule.finrank_sup_span_singleton ne
  have rank := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at rank
  obtain ⟨wr,r,hr⟩ := hreset
  have out : row δ S wr ∉ H := by
    intro h
    obtain ⟨x,hx,y,hy,e⟩ := Submodule.mem_sup.mp h
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have he := congrArg T e
    rw [map_add,map_smul,LinearMap.mem_ker.mp hx,zero_add,init] at he
    have hrow : T (row δ S wr) = (4:ℕ) • Pi.basisFun ℚ (Fin n) (δ r a) := by
      rw [show T = transfer δ a from rfl, transfer_row]
      simp only [row,act_append,act_singleton,hr,Finset.sum_const,hS4]
    rw [hrow] at he
    obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_ne (show 1 < S.card by omega) (δ r a)
    have hc : c = 0 := by
      simpa [Pi.smul_apply,indic_eval,hi,Pi.single_apply,hi',Ne.symm hi'] using congrFun he i
    simpa [hc,Pi.single_apply] using congrFun he (δ r a)
  have bound := row_span_finrank_bound δ S (by omega) H wr out (n-3) (by
    intro w hw
    exact Submodule.mem_sup.mpr ⟨row δ S w - row δ S [], by
      rw [LinearMap.mem_ker,map_sub,short w hw,init,sub_self],_,
      Submodule.subset_span (Set.mem_singleton _),sub_add_cancel _ _⟩)
  unfold H at bound
  omega



private noncomputable def moverFiber {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n) (b : Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p : Fin n => δ p b = q)

private noncomputable def moverOutside {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n) (b : Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ \ insert q (moverFiber δ q b)

private noncomputable def commonOutside {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ \ insert q (commonFiber δ q)

private noncomputable def imgA {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (a : Fin k) : Finset (Fin n) := by
  classical
  exact Finset.univ.image (fun p : Fin n => δ p a)

private noncomputable def fiberA {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (a : Fin k) (z : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun p : Fin n => δ p a = z)

private structure R4Base where
  n : ℕ
  k : ℕ
  δ : OMA.S_sync_avoiding_word_2n_2.Aut n k
  hn : 8 ≤ n
  hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ
  hreset : ∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w
  hr4 : ∀ c : Fin k, 4 ≤ (Finset.univ.image (fun p : Fin n => δ p c)).card
  a : Fin k
  ha4 : (Finset.univ.image (fun p : Fin n => δ p a)).card = 4
  q : Fin n
  havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q
  hlong : ∀ w : List (Fin k), w.length ≤ 2 * n - 2 →
    ∃ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p = q

private noncomputable abbrev R4Base.f (B : R4Base) (S : Finset (Fin B.n)) : ℕ :=
  cost B.δ B.q B.havoid S

private noncomputable abbrev R4Base.ρ (B : R4Base) (p : Fin B.n) : ℕ :=
  dist B.δ B.q B.hstrong p

private noncomputable abbrev R4Base.h (B : R4Base) : ℕ :=
  maxPair B.δ B.q B.havoid

private noncomputable abbrev R4Base.u (B : R4Base) : ℕ :=
  B.n - B.h

private noncomputable def R4Base.S (B : R4Base) : Finset (Fin B.n) :=
  imgA B.δ B.a

private noncomputable abbrev R4Base.D (B : R4Base) : ℕ :=
  B.f B.S

private lemma R4Base.mem_of_f_pos (B : R4Base) {S : Finset (Fin B.n)} (h : 0 < B.f S) : B.q ∈ S :=
  mem_of_cost_pos B.δ B.q B.havoid h

private lemma R4Base.pair_ge2 (B : R4Base) (P : Finset (Fin B.n)) (hP : P.card = 2) (h2 : 2 ≤ B.f P) :
    ∃ p ∈ commonFiber B.δ B.q, P = {B.q, p} :=
  pair_ge_two_mem_commonFiber B.δ B.q B.havoid P hP h2

private lemma R4Base.f_P0_ge (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q) :
    B.h - 1 ≤ B.f {B.q, B.δ B.q b} :=
  cost_P0_ge B.δ B.q (by have := B.hn; omega) B.havoid b hb

private lemma R4Base.ρ_le_of_path (B : R4Base) (p : Fin B.n) (w : List (Fin B.k))
    (hw : OMA.S_sync_avoiding_word_2n_2.act B.δ w p = B.q) : B.ρ p ≤ w.length :=
  dist_le_of_path B.δ B.q B.hstrong p w hw

private lemma R4Base.f_le_add_img (B : R4Base) (S : Finset (Fin B.n)) (w : List (Fin B.k)) :
    B.f S ≤ w.length + B.f (img B.δ w S) :=
  cost_le_add_img B.δ B.q B.havoid S w

private lemma R4Base.exists_at_dist_le (B : R4Base) (p : Fin B.n) (d : ℕ) (hd : d ≤ B.ρ p) :
    ∃ x : Fin B.n, B.ρ x = d :=
  exists_point_at_dist_le B.δ B.q B.hstrong p d hd

private lemma R4Base.f_univ_ge (B : R4Base) : 2 * B.n - 1 ≤ B.f Finset.univ := by
  by_contra hlt
  rcases cost_spec B.δ B.q B.havoid Finset.univ with ⟨w, hwlen, hwav⟩
  rcases B.hlong w (by change w.length = B.f Finset.univ at hwlen; omega) with ⟨p, hp⟩
  exact hwav (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)

private lemma R4Base.S_card (B : R4Base) : B.S.card = 4 := by
  classical
  simpa [R4Base.S, imgA] using B.ha4

private lemma R4Base.D_ge (B : R4Base) : 2 * B.n - 2 ≤ B.D := by
  have h1 : B.f Finset.univ ≤ 1 + B.f (img B.δ [B.a] Finset.univ) := by
    simpa [R4Base.f, List.length_singleton] using cost_le_add_img B.δ B.q B.havoid Finset.univ [B.a]
  have himg : img B.δ [B.a] Finset.univ = B.S := by
    classical
    ext x; simp [img, R4Base.S, imgA, act_singleton]
  rw [himg] at h1
  have hu := B.f_univ_ge
  change B.f Finset.univ ≤ 1 + B.D at h1
  omega

private lemma R4Base.dist_moverFiber_one (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q)
    (p : Fin B.n) (hp : p ∈ moverFiber B.δ B.q b) : B.ρ p = 1 := by
  classical
  have hpb : B.δ p b = B.q := (Finset.mem_filter.mp hp).2
  have hne : p ≠ B.q := fun h => hb (h ▸ hpb)
  have hle : B.ρ p ≤ 1 := by
    simpa [R4Base.ρ, List.length_singleton] using dist_le_of_path B.δ B.q B.hstrong p [b] hpb
  have hpos : 0 < B.ρ p := by
    by_contra h0
    exact hne ((dist_eq_zero_iff B.δ B.q B.hstrong p).mp (by change B.ρ p = 0; omega))
  omega

private lemma R4Base.mem_moverOutside_of_dist_ge2 (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q)
    (x : Fin B.n) (hx : 2 ≤ B.ρ x) : x ∈ moverOutside B.δ B.q b := by
  classical
  simp only [moverOutside, moverFiber, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
    Finset.mem_filter, true_and, not_or]
  refine ⟨?_, ?_⟩
  · intro hxq
    have h0 := (dist_eq_zero_iff B.δ B.q B.hstrong x).mpr hxq
    change B.ρ x = 0 at h0
    omega
  · intro hxb
    have h1 := B.dist_moverFiber_one b hb x (by simp [moverFiber, hxb])
    omega

private lemma R4Base.card_moverOutside_ge_dist_sub_one (B : R4Base) (b : Fin B.k)
    (hb : B.δ B.q b ≠ B.q) (x : Fin B.n) (hx : 1 ≤ B.ρ x) :
    B.ρ x - 1 ≤ (moverOutside B.δ B.q b).card := by
  have sub : Finset.Icc 2 (B.ρ x) ⊆ (moverOutside B.δ B.q b).image B.ρ := by
    intro d hd
    obtain ⟨i,hi⟩ := B.exists_at_dist_le x d (Finset.mem_Icc.mp hd).2
    exact Finset.mem_image.mpr ⟨i,B.mem_moverOutside_of_dist_ge2 b hb i
      (hi.symm ▸ (Finset.mem_Icc.mp hd).1),hi⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Nat.card_Icc] at this
  omega
private lemma R4Base.mover_v_le (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q) :
    2 ≤ (moverOutside B.δ B.q b).card ∧ (moverOutside B.δ B.q b).card ≤ B.u ∧
    (moverFiber B.δ B.q b).card ≤ B.n - 3 ∧ B.h ≤ B.n - 2 := by
  classical
  have hq_not : B.q ∉ moverFiber B.δ B.q b := by simp [moverFiber, hb]
  have himg_sub : Finset.univ.image (fun p : Fin B.n => B.δ p b) ⊆
      insert B.q ((Finset.univ \ moverFiber B.δ B.q b).image (fun p : Fin B.n => B.δ p b)) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    by_cases hp : p ∈ moverFiber B.δ B.q b
    · rw [(Finset.mem_filter.mp hp).2]; exact Finset.mem_insert_self B.q _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩)
  have hEb_le : (moverFiber B.δ B.q b).card ≤ B.n - 3 := by
    have h1 := Finset.card_le_card himg_sub
    have h2 := Finset.card_insert_le B.q ((Finset.univ \ moverFiber B.δ B.q b).image (fun p : Fin B.n => B.δ p b))
    have h3 : ((Finset.univ \ moverFiber B.δ B.q b).image (fun p : Fin B.n => B.δ p b)).card ≤
        (Finset.univ \ moverFiber B.δ B.q b).card := Finset.card_image_le
    have h4 : (Finset.univ \ moverFiber B.δ B.q b).card = B.n - (moverFiber B.δ B.q b).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hrb := B.hr4 b
    omega
  have hUb_card : (moverOutside B.δ B.q b).card = B.n - 1 - (moverFiber B.δ B.q b).card := by
    rw [moverOutside, Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hq_not,
      Finset.card_univ, Fintype.card_fin]
    omega
  have hE_sub : commonFiber B.δ B.q ⊆ moverFiber B.δ B.q b := by
    intro p hp
    simp only [commonFiber, moverFiber, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp b hb
  have hE_le := Finset.card_le_card hE_sub
  have hh_le : B.h ≤ (commonFiber B.δ B.q).card + 1 :=
    maxPair_le_commonFiber_succ B.δ B.q (by have := B.hn; omega) B.havoid
  have hu_def : B.u = B.n - B.h := rfl
  have hn8 := B.hn
  omega

-- A mover sends every set of cost at least two onto both marked points.
private lemma R4Base.mover_in (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q)
    {T : Finset (Fin B.n)} (h : 2 ≤ B.f T) :
    ({B.q, B.δ B.q b} : Finset (Fin B.n)) ⊆ img B.δ [b] T := by
  have step := B.f_le_add_img T [b]
  rw [List.length_singleton] at step
  exact Finset.insert_subset (B.mem_of_f_pos (by omega)) (Finset.singleton_subset_iff.mpr
    (Finset.mem_image.mpr ⟨B.q,B.mem_of_f_pos (by omega),rfl⟩))

private lemma R4Base.pair_card (B : R4Base) {T : Finset (Fin B.n)}
    (ht : T.card ≤ 2) (h : 2 ≤ B.f T) : T.card = 2 := by
  obtain ⟨b,hb⟩ := exists_mover B.δ B.q B.havoid
  have le := (Finset.card_le_card (B.mover_in b hb h)).trans (card_img_le _ _ _)
  rw [Finset.card_pair hb.symm] at le
  exact le_antisymm ht le

private lemma R4Base.retract (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q)
    {P : Finset (Fin B.n)} (hp : P.card ≤ 2) (w : List (Fin B.k))
    (h : w.length + 2 ≤ B.f P) :
    img B.δ (w ++ [b]) P = {B.q,B.δ B.q b} := by
  rw [img_append]
  have step := B.f_le_add_img P w
  refine (Finset.eq_of_subset_of_card_le (B.mover_in b hb (T:=img B.δ w P) (by omega)) ?_).symm
  rw [Finset.card_pair hb.symm]
  exact (card_img_le _ _ _).trans ((card_img_le _ _ _).trans hp)

/- Move one of the extra points out of the complement of the fibre, then
append the mover. Its image collides with an image of the marked pair. -/
private lemma R4Base.absorb (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q)
    {T : Finset (Fin B.n)} (sub : ({B.q,B.δ B.q b} : Finset (Fin B.n)) ⊆ T)
    (ht : 2 < T.card)
    (room : (moverOutside B.δ B.q b).card - (T.card - 2) + 3 ≤ B.f {B.q,B.δ B.q b}) :
    ∃ W : Finset (Fin B.n), ({B.q,B.δ B.q b} : Finset (Fin B.n)) ⊆ W ∧ W.card < T.card ∧
      B.f T ≤ (moverOutside B.δ B.q b).card - (T.card - 2) + 2 + B.f W := by
  let P : Finset (Fin B.n) := {B.q,B.δ B.q b}
  let U := moverOutside B.δ B.q b
  have cnt : (T \ P).card = T.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub,Finset.card_pair hb.symm]
  have un : U.card < B.n := by
    have hq : B.q ∉ U := by simp [U,moverOutside]
    have := Finset.card_lt_card (show U ⊂ Finset.univ from
      ⟨Finset.subset_univ _,fun h => hq (h (Finset.mem_univ _))⟩)
    simpa using this
  obtain ⟨p,hp,w,len,out⟩ := exists_word_exit B.δ B.hstrong (T \ P) U
    (Finset.card_pos.mp (by omega)) un
  rw [cnt] at len
  change U.card - (T.card - 2) + 3 ≤ B.f P at room
  have ret : img B.δ (w ++ [b]) P = P :=
    B.retract b hb (P:=P) Finset.card_le_two w (by omega)
  have hit : OMA.S_sync_avoiding_word_2n_2.act B.δ (w ++ [b]) p ∈ P := by
    simp only [U,moverOutside,Finset.mem_sdiff,Finset.mem_univ,true_and,not_not,
      Finset.mem_insert,moverFiber,Finset.mem_filter] at out
    rw [act_append,act_singleton]
    rcases out with h|h <;> simp [P,h]
  have h := B.f_le_add_img T (w ++ [b])
  rw [List.length_append,List.length_singleton] at h
  have sub' : P ⊆ img B.δ (w ++ [b]) T := ret ▸ img_mono B.δ (w ++ [b]) sub
  refine ⟨img B.δ (w ++ [b]) T,sub',?_,?_⟩
  · apply lt_of_le_of_ne (card_img_le _ _ _)
    intro eq
    have inj := injOn_of_card_img_eq B.δ (w ++ [b]) T eq
    have hmem : OMA.S_sync_avoiding_word_2n_2.act B.δ (w ++ [b]) p ∈ img B.δ (w ++ [b]) P := by
      rw [ret]; exact hit
    obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hmem
    exact (Finset.mem_sdiff.mp hp).2 (inj (sub hx) (Finset.mem_sdiff.mp hp).1 he ▸ hx)
  · change B.f T ≤ U.card - (T.card-2) + 2 + _
    omega

private lemma R4Base.mover_v_ge (B : R4Base) (b : Fin B.k) (hb : B.δ B.q b ≠ B.q) :
    B.h - 2 ≤ (moverOutside B.δ B.q b).card := by
  have hvb := B.mover_v_le b hb
  have hn := B.hn
  have hd := B.D_ge
  have hu : B.u = B.n - B.h := rfl
  have hp := B.f_P0_ge b hb
  have step : B.D ≤ 1 + B.f (img B.δ [b] B.S) := B.f_le_add_img _ [b]
  have large {T : Finset (Fin B.n)} (h : B.h < B.f T) : 2 < T.card :=
    lt_of_not_ge fun hc => h.not_ge (cost_le_maxPair B.δ B.q (by omega) B.havoid T hc)
  by_contra small
  have sub := B.mover_in b hb (T:=B.S) (show 2 ≤ B.D by omega)
  have card := card_img_le B.δ [b] B.S
  rw [B.S_card] at card
  have ht : 2 < (img B.δ [b] B.S).card := large (by omega)
  obtain ⟨W,hW,ltW,stepW⟩ := B.absorb b hb sub ht (by omega)
  have hw : 2 < W.card := large (by omega)
  obtain ⟨V,_,ltV,stepV⟩ := B.absorb b hb hW hw (by omega)
  have hv : 2 < V.card := large (by omega)
  omega

private lemma R4Base.u_ge3_and_h_le (B : R4Base) : 3 ≤ B.u ∧ B.h ≤ B.u + 2 := by
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  have h1 := B.mover_v_ge b0 hb0
  have h2 := (B.mover_v_le b0 hb0).2.1
  have hn8 := B.hn
  have hu_def : B.u = B.n - B.h := rfl
  have hh_le := (B.mover_v_le b0 hb0).2.2.2
  omega

private lemma R4Base.S_uncomp (B : R4Base) (w : List (Fin B.k)) (hw : w.length ≤ B.u - 2) :
    B.q ∈ img B.δ w B.S ∧ (img B.δ w B.S).card = 4 := by
  have hDge := B.D_ge
  have hS4 := B.S_card
  have hu_def : B.u = B.n - B.h := rfl
  have hn8 := B.hn
  have hh_le := (B.u_ge3_and_h_le).2
  have hfw : B.n + B.h ≤ B.f (img B.δ w B.S) := by
    have h1 := cost_le_add_img B.δ B.q B.havoid B.S w
    change B.D ≤ w.length + B.f (img B.δ w B.S) at h1
    omega
  have hq_in : B.q ∈ img B.δ w B.S := B.mem_of_f_pos (by omega)
  have hle4 : (img B.δ w B.S).card ≤ 4 := le_trans (card_img_le B.δ w B.S) (by omega)
  by_contra hne
  have hlt4 : (img B.δ w B.S).card ≤ 3 := by
    have : (img B.δ w B.S).card ≠ 4 := fun h4 => hne ⟨hq_in, h4⟩
    omega
  have htr := triple_cost_le B.δ B.q (by omega) B.havoid (img B.δ w B.S) hlt4
  change B.f (img B.δ w B.S) ≤ B.n - 1 + B.h at htr
  omega

private lemma R4Base.q_mem_S (B : R4Base) : B.q ∈ B.S := by
  have h := (B.S_uncomp [] (Nat.zero_le _)).1
  rwa [img_nil] at h

private structure R4Split extends R4Base where
  x0 : Fin n
  y : Fin n
  z : Fin n
  hx0q : x0 ≠ q
  hyq : y ≠ q
  hzq : z ≠ q
  hx0y : x0 ≠ y
  hx0z : x0 ≠ z
  hyz : y ≠ z
  hSeq : toR4Base.S = {q, x0, y, z}
  hlc : toR4Base.f {q, x0, z} ≤ toR4Base.f {q, x0, y}
  hlow : toR4Base.f {q, y, z} ≤ toR4Base.f {q, x0, z}

private abbrev R4Split.P (B : R4Split) : Finset (Fin B.n) := {B.q, B.x0}
private def R4Split.C (B : R4Split) : Finset (Fin B.n) := {B.q, B.x0, B.y}
private def R4Split.C' (B : R4Split) : Finset (Fin B.n) := {B.q, B.x0, B.z}
private noncomputable abbrev R4Split.c (B : R4Split) : ℕ := B.f B.C
private noncomputable abbrev R4Split.l (B : R4Split) : ℕ := B.f B.C'
private noncomputable abbrev R4Split.g (B : R4Split) : ℕ := B.f B.P
private noncomputable abbrev R4Split.kk (B : R4Split) : ℕ := B.D - B.c - 2
private noncomputable def R4Split.Fz (B : R4Split) : Finset (Fin B.n) := fiberA B.δ B.a B.z

private lemma R4Base.exists_split (B : R4Base) : Nonempty { S : R4Split // S.toR4Base = B } := by
  -- Rank the three deletions by successively maximizing their costs.
  let R := B.S.erase B.q
  have size : R.card = 3 := by
    rw [Finset.card_erase_of_mem B.q_mem_S,B.S_card]
  obtain ⟨z,hz,best⟩ := Finset.exists_max_image R (fun v => B.f (B.S.erase v))
    (Finset.card_pos.mp (by omega))
  have n := Finset.card_erase_of_mem hz
  obtain ⟨y,hy,second⟩ := Finset.exists_max_image (R.erase z) (fun v => B.f (B.S.erase v))
    (Finset.card_pos.mp (by omega))
  have m := Finset.card_erase_of_mem hy
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp (show ((R.erase z).erase y).card = 1 by omega)
  have hx' : x ∈ (R.erase z).erase y := by simp [hx]
  obtain ⟨xy,xr⟩ := Finset.mem_erase.mp hx'
  obtain ⟨xz,xs⟩ := Finset.mem_erase.mp xr
  obtain ⟨yz,ys⟩ := Finset.mem_erase.mp hy
  have xq := (Finset.mem_erase.mp xs).1
  have yq := (Finset.mem_erase.mp ys).1
  have zq := (Finset.mem_erase.mp hz).1
  have eq : B.S = {B.q,x,y,z} := by
    have t : B.S = insert B.q (insert z (insert y {x})) := by
      rw [← hx,Finset.insert_erase hy,Finset.insert_erase hz]
      exact (Finset.insert_erase B.q_mem_S).symm
    rw [t]
    ext p; simp; tauto
  have ex : B.S.erase x = {B.q,y,z} := by ext; simp [eq]; grind
  have ey : B.S.erase y = {B.q,x,z} := by ext; simp [eq]; grind
  have ez : B.S.erase z = {B.q,x,y} := by ext; simp [eq]; grind
  exact ⟨⟨⟨B,x,y,z,xq,yq,zq,xy,xz,yz,eq,by rw [← ey,← ez]; exact best y ys,
    by rw [← ex,← ey]; exact second x xr⟩,rfl⟩⟩

private lemma R4Split.P_card (B : R4Split) : B.P.card = 2 :=
  Finset.card_pair B.hx0q.symm

private lemma R4Split.C_card (B : R4Split) : B.C.card = 3 := by
  rw [R4Split.C, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [B.hx0y]
  · simp [B.hx0q.symm, B.hyq.symm]

private lemma R4Split.C'_card (B : R4Split) : B.C'.card = 3 := by
  rw [R4Split.C', Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [B.hx0z]
  · simp [B.hx0q.symm, B.hzq.symm]

private lemma R4Split.z_not_C (B : R4Split) : B.z ∉ B.C := by
  simp [R4Split.C, B.hzq, B.hx0z.symm, B.hyz.symm]

private lemma R4Split.S_eq_ins_z (B : R4Split) : B.S = insert B.z B.C := by
  rw [B.hSeq,R4Split.C]
  ext; simp; tauto

private lemma R4Split.C_eq_ins_yP (B : R4Split) : B.C = insert B.y B.P := by
  rw [R4Split.C, Finset.pair_comm B.x0 B.y, Finset.insert_comm B.q B.y]

private lemma R4Split.C'_eq_ins_zP (B : R4Split) : B.C' = insert B.z B.P := by
  rw [R4Split.C', Finset.pair_comm B.x0 B.z, Finset.insert_comm B.q B.z]

private lemma R4Split.S_eq_ins_zyP (B : R4Split) : B.S = insert B.z (insert B.y B.P) := by
  rw [B.S_eq_ins_z, B.C_eq_ins_yP]

private lemma R4Split.drop_bound (B : R4Split) (T : Finset (Fin B.n)) (hT : T ⊂ B.S) :
    T ⊆ B.C ∨ B.f T ≤ B.l := by
  obtain ⟨s,hs,miss⟩ := Finset.exists_of_ssubset hT
  have sub := hT.1
  rw [B.hSeq] at hs sub
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact .inr (le_trans ((cost_eq_zero_iff B.δ B.q B.havoid T).mpr miss).le (Nat.zero_le _))
  · right
    refine (cost_mono B.δ B.q B.havoid ?_).trans B.hlow
    intro t ht; have := sub ht; simp at this ⊢; grind
  · right
    refine cost_mono B.δ B.q B.havoid ?_
    intro t ht; have := sub ht; simp [R4Split.C'] at this ⊢; grind
  · left
    intro t ht; have := sub ht; simp [R4Split.C] at this ⊢; grind

private lemma R4Split.proper_le_c (B : R4Split) (T : Finset (Fin B.n)) (hT : T ⊂ B.S) :
    B.f T ≤ B.c := by
  exact (B.drop_bound T hT).elim (cost_mono B.δ B.q B.havoid) (fun h => h.trans B.hlc)

private lemma R4Split.c_bounds (B : R4Split) :
    B.n ≤ B.c ∧ B.c ≤ B.n - 1 + B.h ∧ B.kk + B.c + 2 = B.D ∧ B.u - 3 ≤ B.kk := by
  have hn8 := B.hn
  have hDge := B.D_ge
  have hS4 := B.S_card
  have hu3 := B.u_ge3_and_h_le.1
  have hu_def : B.u = B.n - B.h := rfl
  have hc_ge : B.n ≤ B.c := by
    rcases quad_exists_proper_subset B.δ (by omega) B.hreset B.a B.ha4 with ⟨w, hwlen, hcard3⟩
    have hsub : img B.δ (w ++ [B.a]) B.S ⊆ B.S := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
      rw [act_append, act_singleton]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hssub : img B.δ (w ++ [B.a]) B.S ⊂ B.S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by
        change (img B.δ (w ++ [B.a]) B.S).card ≤ 3 at hcard3
        rw [heq, hS4] at hcard3; omega⟩
    have h1 := B.proper_le_c _ hssub
    have h2 := cost_le_add_img B.δ B.q B.havoid B.S (w ++ [B.a])
    simp only [List.length_append, List.length_singleton] at h2
    change B.D ≤ w.length + 1 + B.f (img B.δ (w ++ [B.a]) B.S) at h2
    omega
  have hc_le : B.c ≤ B.n - 1 + B.h :=
    triple_cost_le B.δ B.q (by omega) B.havoid B.C (by rw [B.C_card])
  have hkk_def : B.kk = B.D - B.c - 2 := rfl
  omega

private lemma R4Split.eq1a (B : R4Split) (w : List (Fin B.k)) (hw : w.length ≤ B.kk) :
    img B.δ (w ++ [B.a]) B.S = B.S := by
  have hcb := B.c_bounds
  have hsub : img B.δ (w ++ [B.a]) B.S ⊆ B.S := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    rw [act_append, act_singleton]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  by_contra hne
  have h1 := B.proper_le_c _ (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
  have h2 := cost_le_add_img B.δ B.q B.havoid B.S (w ++ [B.a])
  simp only [List.length_append, List.length_singleton] at h2
  change B.D ≤ w.length + 1 + B.f (img B.δ (w ++ [B.a]) B.S) at h2
  omega

private lemma R4Split.eq1b (B : R4Split) (w : List (Fin B.k))
    (hw : w.length + max B.h B.l + 2 ≤ B.c) :
    img B.δ (w ++ [B.a]) B.C = B.C := by
  have hn8 := B.hn
  have hS4 := B.S_card
  have hC3 := B.C_card
  have hsub : img B.δ (w ++ [B.a]) B.C ⊆ B.S := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
    rw [act_append, act_singleton]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  have hf_gt : max B.h B.l < B.f (img B.δ (w ++ [B.a]) B.C) := by
    have h2 := cost_le_add_img B.δ B.q B.havoid B.C (w ++ [B.a])
    simp only [List.length_append, List.length_singleton] at h2
    change B.c ≤ w.length + 1 + B.f (img B.δ (w ++ [B.a]) B.C) at h2
    omega
  have hcard3 : (img B.δ (w ++ [B.a]) B.C).card = 3 := by
    have hle := card_img_le B.δ (w ++ [B.a]) B.C
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ (w ++ [B.a]) B.C) (by omega)
    change B.f (img B.δ (w ++ [B.a]) B.C) ≤ B.h at hp
    omega
  have hssub : img B.δ (w ++ [B.a]) B.C ⊂ B.S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq, hS4] at hcard3; omega⟩
  rcases B.drop_bound _ hssub with hs|hs
  · exact Finset.eq_of_subset_of_card_le hs (by omega)
  · omega

private lemma R4Split.ballC_disj (B : R4Split) (rad : ℕ)
    (hrad : rad + max B.h B.l + 2 ≤ B.c) : Disjoint (ball B.δ B.C rad) B.Fz := by
  classical
  rw [Finset.disjoint_left]
  intro p hpC hpFz
  rw [mem_ball_iff] at hpC
  rcases hpC with ⟨s, hsC, w, hw, rfl⟩
  have hCeq := B.eq1b w (by omega)
  have hzC : B.z ∈ B.C := by
    rw [← hCeq, img_append]
    have hpa : B.δ (OMA.S_sync_avoiding_word_2n_2.act B.δ w s) B.a = B.z := (Finset.mem_filter.mp hpFz).2
    rw [← hpa]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨s, hsC, rfl⟩, act_singleton B.δ B.a _⟩
  exact B.z_not_C hzC

private lemma R4Split.ballz_sub (B : R4Split) (rad : ℕ) (hradk : rad ≤ B.kk)
    (hradc : rad + max B.h B.l + 2 ≤ B.c) : ball B.δ {B.z} rad ⊆ B.Fz := by
  classical
  intro p hp
  rw [mem_ball_iff] at hp
  rcases hp with ⟨s, hs, w, hw, rfl⟩
  rw [Finset.mem_singleton.mp hs]
  rw [R4Split.Fz, fiberA, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have hSeq_w := B.eq1a w (by omega)
  have hCeq_w := B.eq1b w (by omega)
  have h1 : img B.δ (w ++ [B.a]) B.S =
      insert (OMA.S_sync_avoiding_word_2n_2.act B.δ (w ++ [B.a]) B.z) B.C := by
    rw [B.S_eq_ins_z, img_insert, hCeq_w]
  rw [hSeq_w, B.S_eq_ins_z] at h1
  have hz_mem : B.z ∈ insert (OMA.S_sync_avoiding_word_2n_2.act B.δ (w ++ [B.a]) B.z) B.C := by
    rw [← h1]; exact Finset.mem_insert_self B.z B.C
  rcases Finset.mem_insert.mp hz_mem with heq | hzC
  · rw [act_append, act_singleton] at heq; exact heq.symm
  · exact False.elim (B.z_not_C hzC)

-- Section 3: The case l <= h
private lemma R4Split.l_gt_h (B : R4Split) (hc4 : B.h + 4 ≤ B.c) : B.h < B.l := by
  classical
  have hn8 := B.hn
  have hS4 := B.S_card
  have hC3 := B.C_card
  have hDge := B.D_ge
  have hcb := B.c_bounds
  have hu3 := B.u_ge3_and_h_le.1
  have hu_def : B.u = B.n - B.h := rfl
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  have hb0_v := B.mover_v_le b0 hb0
  by_contra hle
  have hmax : max B.h B.l = B.h := max_eq_left (by omega)
  let rad : ℕ := B.c - B.h - 2
  have hrad2 : 2 ≤ rad := by omega
  have hrad_eq : rad + max B.h B.l + 2 = B.c := by omega
  have hrad_lt_kk : rad < B.kk := by
    by_contra hge
    have hdisj : Disjoint (ball B.δ B.C rad) (ball B.δ {B.z} B.kk) :=
      Finset.disjoint_of_subset_right (B.ballz_sub B.kk le_rfl (by omega)) (B.ballC_disj rad hrad_eq.le)
    have hsum : (ball B.δ B.C rad).card + (ball B.δ {B.z} B.kk).card ≤ B.n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (ball B.δ B.C rad ∪ ball B.δ {B.z} B.kk)
    have h1 := ball_growth B.δ B.hstrong B.C (by simp [R4Split.C]) rad
    have h2 := ball_growth B.δ B.hstrong {B.z} (Finset.singleton_nonempty B.z) B.kk
    simp only [Finset.card_singleton] at h2
    omega
  have h2rad : 2 * rad + 4 ≤ B.n := by
    have hdisj : Disjoint (ball B.δ B.C rad) (ball B.δ {B.z} rad) :=
      Finset.disjoint_of_subset_right (B.ballz_sub rad (by omega) hrad_eq.le) (B.ballC_disj rad hrad_eq.le)
    have hsum : (ball B.δ B.C rad).card + (ball B.δ {B.z} rad).card ≤ B.n := by
      rw [← Finset.card_union_of_disjoint hdisj]
      simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (ball B.δ B.C rad ∪ ball B.δ {B.z} rad)
    have h1 := ball_growth B.δ B.hstrong B.C (by simp [R4Split.C]) rad
    have h2 := ball_growth B.δ B.hstrong {B.z} (Finset.singleton_nonempty B.z) rad
    simp only [Finset.card_singleton] at h2
    omega
  have hh_ge4 : 4 ≤ B.h := by omega
  let P0 : Finset (Fin B.n) := {B.q, B.δ B.q b0}
  have hballz_U : ball B.δ {B.z} rad ⊆ moverOutside B.δ B.q b0 := by
    intro p hp
    rw [mem_ball_iff] at hp
    rcases hp with ⟨s, hs, w, hw, rfl⟩
    rw [Finset.mem_singleton.mp hs]
    have hSw4 : (img B.δ w B.S).card = 4 := by
      have hwa := B.eq1a w (by omega)
      have h1 : (img B.δ (w ++ [B.a]) B.S).card ≤ (img B.δ w B.S).card := by
        rw [img_append]; exact card_img_le B.δ [B.a] _
      rw [hwa, hS4] at h1
      have h2 := card_img_le B.δ w B.S
      omega
    have hSwb4 : (img B.δ (w ++ [b0]) B.S).card = 4 := by
      have hwa := B.eq1a (w ++ [b0]) (by simp only [List.length_append, List.length_singleton]; omega)
      have h1 : (img B.δ ((w ++ [b0]) ++ [B.a]) B.S).card ≤ (img B.δ (w ++ [b0]) B.S).card := by
        rw [img_append]; exact card_img_le B.δ [B.a] _
      rw [hwa, hS4] at h1
      have h2 := card_img_le B.δ (w ++ [b0]) B.S
      omega
    have hqCw : B.q ∈ img B.δ w B.C := by
      have h1 := cost_le_add_img B.δ B.q B.havoid B.C w
      change B.c ≤ w.length + B.f (img B.δ w B.C) at h1
      exact B.mem_of_f_pos (by omega)
    have hqCwb : B.q ∈ img B.δ (w ++ [b0]) B.C := by
      have h1 := cost_le_add_img B.δ B.q B.havoid B.C (w ++ [b0])
      simp only [List.length_append, List.length_singleton] at h1
      change B.c ≤ w.length + 1 + B.f (img B.δ (w ++ [b0]) B.C) at h1
      exact B.mem_of_f_pos (by omega)
    have hne1 : OMA.S_sync_avoiding_word_2n_2.act B.δ w B.z ≠ B.q := by
      intro heq
      have hsub : img B.δ w B.S = img B.δ w B.C := by
        rw [B.S_eq_ins_z, img_insert, heq, Finset.insert_eq_of_mem hqCw]
      have hc := card_img_le B.δ w B.C
      rw [← hsub, hSw4, hC3] at hc
      omega
    have hne2 : B.δ (OMA.S_sync_avoiding_word_2n_2.act B.δ w B.z) b0 ≠ B.q := by
      intro heq
      have heq' : OMA.S_sync_avoiding_word_2n_2.act B.δ (w ++ [b0]) B.z = B.q := by
        rw [act_append, act_singleton]; exact heq
      have hsub : img B.δ (w ++ [b0]) B.S = img B.δ (w ++ [b0]) B.C := by
        rw [B.S_eq_ins_z, img_insert, heq', Finset.insert_eq_of_mem hqCwb]
      have hc := card_img_le B.δ (w ++ [b0]) B.C
      rw [← hsub, hSwb4, hC3] at hc
      omega
    simp only [moverOutside, moverFiber, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_filter, true_and, not_or]
    exact ⟨hne1, hne2⟩
  let Cb := img B.δ [b0] B.C
  have hCb_cost : B.c - 1 ≤ B.f Cb := by
    have h1 := cost_le_add_img B.δ B.q B.havoid B.C [b0]
    simp only [List.length_singleton] at h1
    change B.c ≤ 1 + B.f Cb at h1
    omega
  have hCb_card : Cb.card = 3 := by
    have hle : Cb.card ≤ 3 := le_trans (card_img_le B.δ [b0] B.C) (by omega)
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid Cb (by omega)
    change B.f Cb ≤ B.h at hp
    omega
  have hqC : B.q ∈ B.C := Finset.mem_insert_self B.q _
  have hqCb : B.q ∈ Cb := B.mem_of_f_pos (by omega)
  have hxbCb : B.δ B.q b0 ∈ Cb := Finset.mem_image.mpr ⟨B.q, hqC, act_singleton B.δ b0 B.q⟩
  have hP0_sub_Cb : P0 ⊆ Cb := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hqCb
    · rw [Finset.mem_singleton.mp hs]; exact hxbCb
  have hP0_card : P0.card = 2 := Finset.card_pair hb0.symm
  have hCb_diff : (Cb \ P0).card = 1 := by rw [Finset.card_sdiff_of_subset hP0_sub_Cb]; omega
  rcases Finset.card_eq_one.mp hCb_diff with ⟨t, ht_eq⟩
  have ht_Cb : t ∈ Cb := (Finset.mem_sdiff.mp (by rw [ht_eq]; exact Finset.mem_singleton_self t)).1
  have hCb_eq_t : Cb = insert t P0 := by
    ext s
    constructor
    · intro hs
      by_cases hP : s ∈ P0
      · exact Finset.mem_insert_of_mem hP
      · have hm : s ∈ Cb \ P0 := Finset.mem_sdiff.mpr ⟨hs, hP⟩
        rw [ht_eq, Finset.mem_singleton] at hm
        exact Finset.mem_insert.mpr (Or.inl hm)
    · intro hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ht_Cb
      · exact hP0_sub_Cb hs
  have hballt_disj : Disjoint (ball B.δ {t} 1) B.Fz := by
    have hsub : ball B.δ {t} 1 ⊆ ball B.δ B.C rad := by
      intro s hs
      rw [mem_ball_iff] at hs ⊢
      rcases hs with ⟨t', ht', w, hw, rfl⟩
      rw [Finset.mem_singleton.mp ht']
      rcases Finset.mem_image.mp ht_Cb with ⟨p, hpC, hpt⟩
      refine ⟨p, hpC, b0 :: w, by simp only [List.length_cons]; omega, ?_⟩
      rw [act_cons]
      simpa [act_singleton] using congrArg (OMA.S_sync_avoiding_word_2n_2.act B.δ w) hpt
    exact Finset.disjoint_of_subset_left hsub (B.ballC_disj rad hrad_eq.le)
  have hballt_U : ball B.δ {t} 1 ⊆ moverOutside B.δ B.q b0 := by
    intro s hs
    rw [mem_ball_iff] at hs
    rcases hs with ⟨t', ht', w, hw, rfl⟩
    rw [Finset.mem_singleton.mp ht']
    have hP0_ge : B.h - 1 ≤ B.f P0 := cost_P0_ge B.δ B.q (by omega) B.havoid b0 hb0
    have hqP0w : B.q ∈ img B.δ w P0 := by
      have h1 := cost_le_add_img B.δ B.q B.havoid P0 w
      change B.f P0 ≤ w.length + B.f (img B.δ w P0) at h1
      exact B.mem_of_f_pos (by omega)
    have hqP0wb : B.q ∈ img B.δ (w ++ [b0]) P0 := by
      have h1 := cost_le_add_img B.δ B.q B.havoid P0 (w ++ [b0])
      simp only [List.length_append, List.length_singleton] at h1
      change B.f P0 ≤ w.length + 1 + B.f (img B.δ (w ++ [b0]) P0) at h1
      exact B.mem_of_f_pos (by omega)
    have hCbw3 : (img B.δ w Cb).card = 3 := by
      have hle := card_img_le B.δ w Cb
      by_contra hne3
      have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ w Cb) (by omega)
      have h1 := cost_le_add_img B.δ B.q B.havoid Cb w
      change B.f Cb ≤ w.length + B.f (img B.δ w Cb) at h1
      change B.f (img B.δ w Cb) ≤ B.h at hp
      omega
    have hCbwb3 : (img B.δ (w ++ [b0]) Cb).card = 3 := by
      have hle := card_img_le B.δ (w ++ [b0]) Cb
      by_contra hne3
      have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ (w ++ [b0]) Cb) (by omega)
      have h1 := cost_le_add_img B.δ B.q B.havoid Cb (w ++ [b0])
      simp only [List.length_append, List.length_singleton] at h1
      change B.f Cb ≤ w.length + 1 + B.f (img B.δ (w ++ [b0]) Cb) at h1
      change B.f (img B.δ (w ++ [b0]) Cb) ≤ B.h at hp
      omega
    have hne1 : OMA.S_sync_avoiding_word_2n_2.act B.δ w t ≠ B.q := by
      intro heq
      have hsub : img B.δ w Cb = img B.δ w P0 := by
        rw [hCb_eq_t, img_insert, heq, Finset.insert_eq_of_mem hqP0w]
      have hc := card_img_le B.δ w P0
      rw [← hsub, hCbw3, hP0_card] at hc
      omega
    have hne2 : B.δ (OMA.S_sync_avoiding_word_2n_2.act B.δ w t) b0 ≠ B.q := by
      intro heq
      have heq' : OMA.S_sync_avoiding_word_2n_2.act B.δ (w ++ [b0]) t = B.q := by
        rw [act_append, act_singleton]; exact heq
      have hsub : img B.δ (w ++ [b0]) Cb = img B.δ (w ++ [b0]) P0 := by
        rw [hCb_eq_t, img_insert, heq', Finset.insert_eq_of_mem hqP0wb]
      have hc := card_img_le B.δ (w ++ [b0]) P0
      rw [← hsub, hCbwb3, hP0_card] at hc
      omega
    simp only [moverOutside, moverFiber, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_filter, true_and, not_or]
    exact ⟨hne1, hne2⟩
  have hdisj_zt : Disjoint (ball B.δ {B.z} rad) (ball B.δ {t} 1) :=
    Finset.disjoint_of_subset_left (B.ballz_sub rad (by omega) hrad_eq.le) hballt_disj.symm
  have hcard_U : (ball B.δ {B.z} rad).card + (ball B.δ {t} 1).card ≤ (moverOutside B.δ B.q b0).card := by
    rw [← Finset.card_union_of_disjoint hdisj_zt]
    exact Finset.card_le_card (Finset.union_subset hballz_U hballt_U)
  have hg1 := ball_growth B.δ B.hstrong {B.z} (Finset.singleton_nonempty B.z) rad
  have hg2 := ball_growth B.δ B.hstrong {t} (Finset.singleton_nonempty t) 1
  simp only [Finset.card_singleton] at hg1 hg2
  omega

/- Reaching all the intermediate levels uses up every available point. -/
private lemma exact_levels {α : Type*} (S : Finset α) (f : α → ℕ) (d : ℕ)
    (hc : S.card = d-1) (hit : ∀ i, 2 ≤ i → i ≤ d → ∃ p ∈ S, f p = i) :
    (∀ p ∈ S, 2 ≤ f p ∧ f p ≤ d) ∧
    ∀ p ∈ S, ∀ q ∈ S, f p = f q → p = q := by
  have sub : Finset.Icc 2 d ⊆ S.image f := by
    intro i hi
    exact Finset.mem_image.mpr (hit i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have eq : (Finset.Icc 2 d).card = S.card := by rw [Nat.card_Icc,hc]; omega
  have im := Finset.eq_of_subset_of_card_le sub (Finset.card_image_le.trans eq.ge)
  refine ⟨fun p hp => Finset.mem_Icc.mp (im.symm ▸ Finset.mem_image_of_mem f hp),?_⟩
  have inj := Finset.card_image_iff.mp (show (S.image f).card = S.card by rw [← im,eq])
  exact fun _ hp _ hq he => inj hp hq he

private lemma R4Base.outside_levels (B : R4Base)
    (b : Fin B.k) (hb : B.δ B.q b ≠ B.q) (d : ℕ)
    (eq : moverOutside B.δ B.q b = commonOutside B.δ B.q)
    (h : (commonOutside B.δ B.q).card = d-1)
    (t : Fin B.n) (ht : B.ρ t = d) :
    (∀ x ∈ commonOutside B.δ B.q, 2 ≤ B.ρ x ∧ B.ρ x ≤ d) ∧
    ∀ x ∈ commonOutside B.δ B.q, ∀ y ∈ commonOutside B.δ B.q,
      B.ρ x = B.ρ y → x = y := by
  apply exact_levels _ _ _ h
  intro i hi he
  obtain ⟨x,hx⟩ := B.exists_at_dist_le t i (by omega)
  exact ⟨x,by rw [← eq]; exact B.mem_moverOutside_of_dist_ge2 b hb x (by omega),hx⟩

-- Change the last letter of a shortest path. A pair of larger cost
-- still has cost at least two one step before the end.
private lemma R4Base.finish_pair (B : R4Base) {t : Fin B.n} {P : Finset (Fin B.n)}
    (hd1 : ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q)
    (b : Fin B.k) (hb : B.δ B.q b ≠ B.q)
    (hp : P.card ≤ 2) (pos : 0 < B.ρ t) (hlt : B.ρ t < B.f P) :
    ∃ w : List (Fin B.k), w.length = B.ρ t ∧
      img B.δ w (insert t P) = {B.q,B.δ B.q b} := by
  rcases dist_spec B.δ B.q B.hstrong t with ⟨w, hwlen, hwt⟩
  change w.length = B.ρ t at hwlen
  let w' := w.take (B.ρ t - 1)
  have hw'_len : w'.length = B.ρ t - 1 := by rw [List.length_take]; omega
  let t' := OMA.S_sync_avoiding_word_2n_2.act B.δ w' t
  have hrt' : B.ρ t' = 1 := by
    have h1 := dist_le_add_act B.δ B.q B.hstrong t w'
    have h2 : B.ρ t' ≤ (w.drop (B.ρ t - 1)).length := by
      refine dist_le_of_path B.δ B.q B.hstrong t' (w.drop (B.ρ t - 1)) ?_
      dsimp only [t', w']
      rwa [← act_append, List.take_append_drop]
    rw [List.length_drop] at h2
    change B.ρ t ≤ w'.length + B.ρ t' at h1
    omega
  have ht'b : B.δ t' b = B.q := (Finset.mem_filter.mp (hd1 t' hrt')).2 b hb
  refine ⟨w'++[b],by rw [List.length_append,List.length_singleton]; omega,?_⟩
  rw [img_insert,B.retract b hb hp w' (by omega),act_append,act_singleton,ht'b]
  simp
private lemma R4Base.triple_distance_test (B : R4Base)
    (hall_u : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → (moverOutside B.δ B.q b).card = B.u)
    (hh2 : 2 ≤ B.h) :
    (∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverFiber B.δ B.q b = commonFiber B.δ B.q) ∧
    (commonFiber B.δ B.q).card = B.h - 1 ∧
    (commonOutside B.δ B.q).card = B.u ∧
    (∀ p ∈ commonFiber B.δ B.q, 2 ≤ B.f {B.q, p} ∧ B.f {B.q, p} ≤ B.h) ∧
    (∀ p1 ∈ commonFiber B.δ B.q, ∀ p2 ∈ commonFiber B.δ B.q, B.f {B.q, p1} = B.f {B.q, p2} → p1 = p2) ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ B.h → ∃ p ∈ commonFiber B.δ B.q, B.f {B.q, p} = i) ∧
    (∀ T : Finset (Fin B.n), T.card = 3 → B.h + 2 ≤ B.f T →
      ∃ p ∈ commonFiber B.δ B.q, ∃ t ∈ commonOutside B.δ B.q,
        T = {B.q, p, t} ∧
        B.ρ t ≤ B.f {B.q, p} ∧
        (B.ρ t < B.f {B.q, p} → B.f T ≤ B.h + B.ρ t) ∧
        ((∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q) →
          ∀ b : Fin B.k, B.δ B.q b ≠ B.q → B.ρ t < B.f {B.q, p} → B.f T ≤ B.f {B.q, B.δ B.q b} + B.ρ t)) := by
  classical
  have hn8 := B.hn
  have hu_def : B.u = B.n - B.h := rfl
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  have hh_le_n2 := (B.mover_v_le b0 hb0).2.2.2
  have hEb_eq_E : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverFiber B.δ B.q b = commonFiber B.δ B.q := by
    intro b hb
    have hq_not : B.q ∉ moverFiber B.δ B.q b := by simp [moverFiber, hb]
    have hUb := hall_u b hb
    have hEb_card : (moverFiber B.δ B.q b).card = B.h - 1 := by
      rw [moverOutside, Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hq_not,
        Finset.card_univ, Fintype.card_fin] at hUb
      omega
    have hsub : commonFiber B.δ B.q ⊆ moverFiber B.δ B.q b := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2 b hb⟩
    have hh_le : B.h ≤ (commonFiber B.δ B.q).card + 1 :=
      maxPair_le_commonFiber_succ B.δ B.q (by omega) B.havoid
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hE_card : (commonFiber B.δ B.q).card = B.h - 1 := by
    have h0 := hEb_eq_E b0 hb0
    have hq_not : B.q ∉ moverFiber B.δ B.q b0 := by simp [moverFiber, hb0]
    have hUb := hall_u b0 hb0
    rw [moverOutside, Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hq_not,
      Finset.card_univ, Fintype.card_fin] at hUb
    have hc := congrArg Finset.card h0
    omega
  have hU_card : (commonOutside B.δ B.q).card = B.u := by
    have h0 := hEb_eq_E b0 hb0
    have hUb := hall_u b0 hb0
    simpa [commonOutside, moverOutside, h0] using hUb
  have hex_i : ∀ i : ℕ, 2 ≤ i → i ≤ B.h → ∃ p ∈ commonFiber B.δ B.q, B.f {B.q, p} = i := by
    intro i hi2 hih
    rcases exists_maxPair B.δ B.q (by omega) B.havoid with ⟨Pm, hPm2, hPmeq⟩
    rcases cost_spec B.δ B.q B.havoid Pm with ⟨wm, hwm_len, hwm_av⟩
    let Pi := img B.δ (wm.take (B.h - i)) Pm
    have hwm_h : wm.length = B.h := hwm_len.trans hPmeq
    have hci : B.f Pi = i := by
      have hct := cost_take_min B.δ B.q B.havoid Pm wm hwm_len hwm_av (B.h - i) (by omega)
      change B.f Pi = B.f Pm - (B.h - i) at hct
      change B.f Pm = B.h at hPmeq
      omega
    have hPi_card : Pi.card = 2 := B.pair_card
      ((card_img_le B.δ _ Pm).trans hPm2.le) (by omega)
    rcases B.pair_ge2 Pi hPi_card (by omega) with ⟨p, hpE, hPeq⟩
    exact ⟨p, hpE, by rw [← hPeq]; exact hci⟩
  have hE_inj_and_rng := exact_levels _ (fun p => B.f {B.q,p}) B.h hE_card hex_i
  refine ⟨hEb_eq_E, hE_card, hU_card, hE_inj_and_rng.1, hE_inj_and_rng.2, hex_i, ?_⟩
  intro T hT3 hTge
  have hqT : B.q ∈ T := B.mem_of_f_pos (by omega)
  have hTb_ge : B.h + 1 ≤ B.f (img B.δ [b0] T) := by
    have h1 := cost_le_add_img B.δ B.q B.havoid T [b0]
    simp only [List.length_singleton] at h1
    change B.f T ≤ 1 + B.f (img B.δ [b0] T) at h1
    omega
  have hTb3 : (img B.δ [b0] T).card = 3 := by
    have hle := card_img_le B.δ [b0] T
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ [b0] T) (by omega)
    change B.f (img B.δ [b0] T) ≤ B.h at hp
    omega
  have hqTb : B.q ∈ img B.δ [b0] T := B.mem_of_f_pos (by omega)
  rcases Finset.mem_image.mp hqTb with ⟨p, hpT, hpb0⟩
  rw [act_singleton] at hpb0
  have hpE : p ∈ commonFiber B.δ B.q := by
    rw [← hEb_eq_E b0 hb0]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpb0⟩
  have hpq : p ≠ B.q := fun h => hb0 (h ▸ hpb0)
  have hrem1 : ((T.erase B.q).erase p).card = 1 := by
    have hp_er : p ∈ T.erase B.q := Finset.mem_erase.mpr ⟨hpq, hpT⟩
    rw [Finset.card_erase_of_mem hp_er, Finset.card_erase_of_mem hqT]
    omega
  rcases Finset.card_eq_one.mp hrem1 with ⟨t, hteq⟩
  have ht_mem : t ∈ (T.erase B.q).erase p := by rw [hteq]; exact Finset.mem_singleton_self t
  have htp : t ≠ p := (Finset.mem_erase.mp ht_mem).1
  have htq : t ≠ B.q := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1
  have htT : t ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).2
  have hTeq : T = {B.q,p,t} := by
    rw [← hteq,Finset.insert_erase (Finset.mem_erase.mpr ⟨hpq,hpT⟩),Finset.insert_erase hqT]
  have htU : t ∈ commonOutside B.δ B.q := by
    simp only [commonOutside, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
    refine ⟨htq, fun htE => ?_⟩
    have htb0 : B.δ t b0 = B.q := (Finset.mem_filter.mp htE).2 b0 hb0
    have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act B.δ [b0]) (T : Set (Fin B.n)) :=
      injOn_of_card_img_eq B.δ [b0] T (by omega)
    exact htp (hinj htT hpT (by simp [act_singleton, htb0, hpb0]))
  have hi_le : B.ρ t ≤ B.f {B.q, p} := by
    by_contra hgt
    rcases cost_spec B.δ B.q B.havoid {B.q, p} with ⟨w, hwlen, hwav⟩
    have hqt : OMA.S_sync_avoiding_word_2n_2.act B.δ w t ≠ B.q := by
      intro heq
      have hd := dist_le_of_path B.δ B.q B.hstrong t w heq
      change B.ρ t ≤ w.length at hd
      change w.length = B.f {B.q, p} at hwlen
      omega
    have havT : B.q ∉ img B.δ w T := by
      intro hqimg
      rcases Finset.mem_image.mp hqimg with ⟨s, hsT, hsw⟩
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hsT
      rcases hsT with h1 | h2 | h3
      · rw [h1] at hsw; exact hwav (Finset.mem_image.mpr ⟨B.q, Finset.mem_insert_self B.q _, hsw⟩)
      · rw [h2] at hsw; exact hwav (Finset.mem_image.mpr ⟨p, Finset.mem_insert_of_mem (Finset.mem_singleton_self p), hsw⟩)
      · rw [h3] at hsw; exact hqt hsw
    have hle := cost_le_of_avoid B.δ B.q B.havoid T w havT
    have hfp := (hE_inj_and_rng.1 p hpE).2
    change B.f T ≤ w.length at hle
    change w.length = B.f {B.q, p} at hwlen
    omega
  have hlt_bound : B.ρ t < B.f {B.q, p} → B.f T ≤ B.h + B.ρ t := by
    intro hlt
    rcases dist_spec B.δ B.q B.hstrong t with ⟨w, hwlen, hwt⟩
    have hqimg : B.q ∈ img B.δ w {B.q, p} := by
      have h1 := cost_le_add_img B.δ B.q B.havoid {B.q, p} w
      change B.f {B.q, p} ≤ w.length + B.f (img B.δ w {B.q, p}) at h1
      change w.length = B.ρ t at hwlen
      exact B.mem_of_f_pos (by omega)
    have himg_eq : img B.δ w T = img B.δ w {B.q, p} := by
      have hTins : T = insert t {B.q, p} := by
        rw [hTeq, Finset.pair_comm p t, Finset.insert_comm B.q t]
      rw [hTins, img_insert, hwt, Finset.insert_eq_of_mem hqimg]
    have h1 := cost_le_add_img B.δ B.q B.havoid T w
    rw [himg_eq] at h1
    have h2 := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ w {B.q, p})
      (le_trans (card_img_le B.δ w {B.q, p}) Finset.card_le_two)
    change B.f T ≤ w.length + B.f (img B.δ w {B.q, p}) at h1
    change B.f (img B.δ w {B.q, p}) ≤ B.h at h2
    change w.length = B.ρ t at hwlen
    omega
  have himpr_bound : (∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q) →
      ∀ b : Fin B.k, B.δ B.q b ≠ B.q → B.ρ t < B.f {B.q, p} → B.f T ≤ B.f {B.q, B.δ B.q b} + B.ρ t := by
    intro hd1 b hb hlt
    have hrt_pos : 0 < B.ρ t := by
      by_contra h0
      exact htq ((dist_eq_zero_iff B.δ B.q B.hstrong t).mp (by change B.ρ t = 0; omega))
    obtain ⟨w,hw,eq⟩ := B.finish_pair hd1 b hb Finset.card_le_two hrt_pos hlt
    have hTins : T = insert t {B.q,p} := by
      rw [hTeq,Finset.pair_comm p t,Finset.insert_comm B.q t]
    have h := B.f_le_add_img T w
    rw [← hTins] at eq
    rw [eq,hw] at h
    exact h.trans_eq (Nat.add_comm _ _)
  exact ⟨p, hpE, t, htU, hTeq, hi_le, hlt_bound, himpr_bound⟩


private lemma R4Base.dist_one_mem_E_of_U_ge2 (B : R4Base)
    (hU2 : ∀ x ∈ commonOutside B.δ B.q, 2 ≤ B.ρ x) :
    ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q := by
  classical
  intro x hx1
  by_contra hxE
  have hxq : x ≠ B.q := by
    intro h
    have h0 := (dist_eq_zero_iff B.δ B.q B.hstrong x).mpr h
    change B.ρ x = 0 at h0
    omega
  have hxU : x ∈ commonOutside B.δ B.q := by
    simp [commonOutside, hxq, hxE]
  have h2 := hU2 x hxU
  omega

private lemma R4Split.compress_via_z_mover (B : R4Split)
    (hd1 : ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q)
    (b0 : Fin B.k) (hb0 : B.δ B.q b0 ≠ B.q)
    (hP0_eq : ({B.q, B.δ B.q b0} : Finset (Fin B.n)) = B.P)
    (hrz_pos : 0 < B.ρ B.z)
    (hrz_lt_g : B.ρ B.z + 1 ≤ B.g) :
    ∃ y' : Fin B.n, B.D ≤ B.ρ B.z + B.f (insert y' B.P) := by
  obtain ⟨w,hw,eq⟩ := B.finish_pair hd1 b0 hb0 B.P_card.le hrz_pos hrz_lt_g
  rw [hP0_eq] at eq
  have sub : B.S = insert B.y (insert B.z B.P) := by rw [B.S_eq_ins_zyP,Finset.insert_comm]
  have h := B.f_le_add_img B.S w
  have he : img B.δ w B.S = insert (OMA.S_sync_avoiding_word_2n_2.act B.δ w B.y) B.P := by
    rw [sub,img_insert,eq]
  rw [he,hw] at h
  exact ⟨_,h⟩

-- Section 5: The boundary u = 3
private lemma R4Split.case_u_eq_three (B : R4Split) (hu3 : B.u = 3) : False := by
  classical
  have hn8 := B.hn
  have hh_le := B.u_ge3_and_h_le.2
  have hu_def : B.u = B.n - B.h := rfl
  have hh5 : B.h = 5 := by omega
  have hn_eq8 : B.n = 8 := by omega
  have hDge : 14 ≤ B.D := by have := B.D_ge; omega
  have hall_u : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → (moverOutside B.δ B.q b).card = B.u := by
    intro b hb
    have h1 := B.mover_v_ge b hb
    have h2 := (B.mover_v_le b hb).2.1
    omega
  rcases B.triple_distance_test hall_u (by omega) with
    ⟨hEb_eq, hE_card, hU_card, hE_rng, hE_inj, hE_surj, hTtest⟩
  have hU_eq_mob : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverOutside B.δ B.q b = commonOutside B.δ B.q := by
    intro b hb; simp [moverOutside, commonOutside, hEb_eq b hb]
  -- For every mover b, compress Sb in at most 3 steps to get f(P0) = 4 and a point t in U of dist 4
  have hmover_step : ∀ b : Fin B.k, B.δ B.q b ≠ B.q →
      B.f {B.q, B.δ B.q b} = 4 ∧ ∃ T : Finset (Fin B.n), T.card = 3 ∧ 10 ≤ B.f T ∧
        ∃ t ∈ commonOutside B.δ B.q, B.ρ t = 4 := by
    intro b hb
    let P0 : Finset (Fin B.n) := {B.q, B.δ B.q b}
    have hP0_ge : 4 ≤ B.f P0 := by have := B.f_P0_ge b hb; unfold P0; omega
    have hP0_card : P0.card = 2 := Finset.card_pair hb.symm
    have hSb4 := (B.S_uncomp [b] (by simp; omega)).2
    have sub := B.mover_in b hb (T:=B.S) (show 2 ≤ B.D by omega)
    have outside := hall_u b hb
    obtain ⟨T,hP0_T,lt,costT⟩ := B.absorb b hb sub (by omega)
      (by change _ ≤ B.f P0; omega)
    have hT_ge10 : 10 ≤ B.f T := by
      have step : B.D ≤ 1 + B.f (img B.δ [b] B.S) := B.f_le_add_img _ [b]
      omega
    have hT_le3 : T.card ≤ 3 := by omega
    have hT3 : T.card = 3 := by
      by_contra hne3
      have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid T (by omega)
      change B.f T ≤ B.h at hp
      omega
    rcases hTtest T hT3 (by omega) with ⟨pE, hpE, tU, htU, hTeq, hrt_le, hrt_lt, _⟩
    have hxbE : B.δ B.q b ∈ commonFiber B.δ B.q := by
      rcases B.pair_ge2 P0 hP0_card (by omega) with ⟨p0, hp0E, hP0eq⟩
      have hmem : B.δ B.q b ∈ ({B.q, p0} : Finset (Fin B.n)) := by
        rw [← hP0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rcases Finset.mem_insert.mp hmem with heq | heq
      · exact False.elim (hb heq)
      · rw [Finset.mem_singleton.mp heq]; exact hp0E
    have hxb_eq : B.δ B.q b = pE := by
      have hmem : B.δ B.q b ∈ T := hP0_T (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [hTeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hq1 | hp1 | ht1
      · exact False.elim (hb hq1)
      · exact hp1
      · exfalso
        rw [← ht1] at htU
        simp [commonOutside, hxbE] at htU
    have hrt_le4 : B.ρ tU ≤ 4 := by
      by_cases h0 : B.ρ tU = 0
      · omega
      · have h1 := B.card_moverOutside_ge_dist_sub_one b hb tU (by omega)
        rw [hU_eq_mob b hb] at h1
        omega
    have hrt_ge : B.f {B.q, pE} ≤ B.ρ tU := by
      by_contra hlt
      have h1 := hrt_lt (by omega)
      omega
    have hfp_eq4 : B.f P0 = 4 := by
      have hfeq : B.f P0 = B.f {B.q, pE} := by simp [P0, hxb_eq]
      omega
    exact ⟨hfp_eq4, T, hT3, hT_ge10, tU, htU, by
      have hfeq : B.f P0 = B.f {B.q, pE} := by simp [P0, hxb_eq]
      omega⟩
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  rcases hmover_step b0 hb0 with ⟨hfP0_4, T0, hT03, hT0_10, t4, ht4U, hrt4⟩
  obtain ⟨hU_ge2,hU_dist_inj⟩ := B.outside_levels b0 hb0 4 (hU_eq_mob b0 hb0)
    (by omega) t4 hrt4
  have hd1 : ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q :=
    B.dist_one_mem_E_of_U_ge2 (fun x hx => (hU_ge2 x hx).1)
  -- Family F3 of triples {q, p, t} with p in E, t in U, f({q, p}) = ρ(t) has card <= 3
  let F3 : Finset (Finset (Fin B.n)) :=
    (Finset.univ : Finset (Finset (Fin B.n))).filter (fun X =>
      ∃ p ∈ commonFiber B.δ B.q, ∃ t ∈ commonOutside B.δ B.q,
        X = {B.q, p, t} ∧ B.f {B.q, p} = B.ρ t)
  have hF3_mem : ∀ X : Finset (Fin B.n), X.card = 3 → 9 ≤ B.f X → X ∈ F3 := by
    intro X hX3 hX9
    rcases hTtest X hX3 (by omega) with ⟨p, hpE, t, htU, hXeq, hrt_le, _, himpr⟩
    have hrt4_le : B.ρ t ≤ 4 := (hU_ge2 t htU).2
    have hreq : B.f {B.q, p} = B.ρ t := by
      by_contra hne
      have h1 := himpr hd1 b0 hb0 (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, p, hpE, t, htU, hXeq, hreq⟩
  have hF3_card : F3.card ≤ 3 := by
    let phi : Fin B.n → Finset (Fin B.n) := fun t =>
      if h : ∃ p ∈ commonFiber B.δ B.q, B.f {B.q, p} = B.ρ t then
        {B.q, Classical.choose h, t}
      else ∅
    have hsub : F3 ⊆ (commonOutside B.δ B.q).image phi := by
      intro X hX
      rcases (Finset.mem_filter.mp hX).2 with ⟨p, hpE, t, htU, rfl, hfeq⟩
      refine Finset.mem_image.mpr ⟨t, htU, ?_⟩
      have hex : ∃ p' ∈ commonFiber B.δ B.q, B.f {B.q, p'} = B.ρ t := ⟨p, hpE, hfeq⟩
      simp only [phi, dif_pos hex]
      have hp_eq : Classical.choose hex = p :=
        hE_inj _ (Classical.choose_spec hex).1 p hpE ((Classical.choose_spec hex).2.trans hfeq.symm)
      rw [hp_eq]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by omega))
  -- All triples have cost <= 11
  have htriple_le11 : ∀ X : Finset (Fin B.n), X.card ≤ 3 → B.f X ≤ 11 := by
    intro X hXle3
    by_contra hgt11
    have hX3 : X.card = 3 := by
      by_contra hne3
      have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid X (by omega)
      change B.f X ≤ B.h at hp
      omega
    have hF3_spec : ∀ Y ∈ F3, Y.card = 3 ∧ B.q ∈ Y := by
      intro Y hY
      rcases (Finset.mem_filter.mp hY).2 with ⟨p, hpE, t, htU, rfl, _⟩
      have hpq : p ≠ B.q := fun h => hb0 (h ▸ (Finset.mem_filter.mp hpE).2 b0 hb0)
      have htq : t ≠ B.q := fun h => by rw [h] at htU; simp [commonOutside] at htU
      have hpt : p ≠ t := fun h => by rw [← h] at htU; simp [commonOutside, hpE] at htU
      refine ⟨?_, Finset.mem_insert_self B.q _⟩
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hpt]
      · simp [hpq.symm, htq.symm]
    have hstay : ∀ w : List (Fin B.k), w.length ≤ 3 → img B.δ w X ∈ F3 := by
      intro w hw
      have hfw : 9 ≤ B.f (img B.δ w X) := by
        have h1 := cost_le_add_img B.δ B.q B.havoid X w
        change B.f X ≤ w.length + B.f (img B.δ w X) at h1
        omega
      have hw3 : (img B.δ w X).card = 3 := by
        have hle := card_img_le B.δ w X
        by_contra hne3
        have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ w X) (by omega)
        change B.f (img B.δ w X) ≤ B.h at hp
        omega
      exact hF3_mem _ hw3 hfw
    have hspan := triple_family_span_bound B.δ B.q B.havoid X hX3 F3 hF3_spec 3 hstay
    omega
  -- c >= 9 = h + 4, so l > h
  have hc_ge9 : 9 ≤ B.c := by
    have hsub : img B.δ [B.a] T0 ⊆ B.S := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
      rw [act_singleton]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    have hcard_le3 : (img B.δ [B.a] T0).card ≤ 3 := le_trans (card_img_le B.δ [B.a] T0) (by omega)
    have hssub : img B.δ [B.a] T0 ⊂ B.S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq, B.S_card] at hcard_le3; omega⟩
    have h1 := B.proper_le_c _ hssub
    have h2 := cost_le_add_img B.δ B.q B.havoid T0 [B.a]
    simp only [List.length_singleton] at h2
    change B.f T0 ≤ 1 + B.f (img B.δ [B.a] T0) at h2
    omega
  have hl_gt5 : 5 < B.l := by have := B.l_gt_h (by omega); omega
  -- S has at most 1 element in E, and both C and C' contain an element of E, so x0 in E and y, z in U
  have hS_inj_b0 : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act B.δ [b0]) (B.S : Set (Fin B.n)) :=
    injOn_of_card_img_eq B.δ [b0] B.S (by rw [(B.S_uncomp [b0] (by simp; omega)).2, B.S_card])
  have hC_has_E : ∃ p ∈ B.C, p ∈ commonFiber B.δ B.q := by
    rcases hTtest B.C B.C_card (by change B.h + 2 ≤ B.c; omega) with ⟨p, hpE, t, _, hCeq, _, _, _⟩
    exact ⟨p, by rw [hCeq]; simp, hpE⟩
  have hC'_has_E : ∃ p ∈ B.C', p ∈ commonFiber B.δ B.q := by
    by_contra hno
    push Not at hno
    have hav : B.q ∉ img B.δ [b0] B.C' := by
      intro hqimg
      rcases Finset.mem_image.mp hqimg with ⟨p, hpC', hpb0⟩
      rw [act_singleton] at hpb0
      exact hno p hpC' (by rw [← hEb_eq b0 hb0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpb0⟩)
    have h1 := cost_le_of_avoid B.δ B.q B.havoid B.C' [b0] hav
    simp only [List.length_singleton] at h1
    change B.l ≤ 1 at h1
    omega
  rcases hC_has_E with ⟨pC, hpCC, hpCE⟩
  rcases hC'_has_E with ⟨pC', hpC'C, hpC'E⟩
  have hp_eq : pC = pC' := by
    have h1 : pC ∈ B.S := by rw [B.S_eq_ins_z]; exact Finset.mem_insert_of_mem hpCC
    have h2 : pC' ∈ B.S := by
      rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpC'C
      rw [B.hSeq]
      rcases hpC'C with rfl | rfl | rfl <;> simp
    exact hS_inj_b0 h1 h2 (by
      simp only [act_singleton]
      rw [(Finset.mem_filter.mp hpCE).2 b0 hb0, (Finset.mem_filter.mp hpC'E).2 b0 hb0])
  have hx0E : B.x0 ∈ commonFiber B.δ B.q := by
    have hpCq : pC ≠ B.q := fun h => hb0 (h ▸ (Finset.mem_filter.mp hpCE).2 b0 hb0)
    rw [R4Split.C, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpCC
    rcases hpCC with hq | hx | hy
    · exact False.elim (hpCq hq)
    · rwa [← hx]
    · rw [← hp_eq, hy] at hpC'C
      rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpC'C
      rcases hpC'C with h1 | h2 | h3
      · exact False.elim (B.hyq h1)
      · exact False.elim (B.hx0y h2.symm)
      · exact False.elim (B.hyz h3)
  have hyU : B.y ∈ commonOutside B.δ B.q := by
    simp only [commonOutside, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
    refine ⟨B.hyq, fun hyE => B.hx0y ?_⟩
    exact hS_inj_b0 (by rw [B.hSeq]; simp) (by rw [B.hSeq]; simp) (by
      simp only [act_singleton]
      rw [(Finset.mem_filter.mp hx0E).2 b0 hb0, (Finset.mem_filter.mp hyE).2 b0 hb0])
  have hzU : B.z ∈ commonOutside B.δ B.q := by
    simp only [commonOutside, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
    refine ⟨B.hzq, fun hzE => B.hx0z ?_⟩
    exact hS_inj_b0 (by rw [B.hSeq]; simp) (by rw [B.hSeq]; simp) (by
      simp only [act_singleton]
      rw [(Finset.mem_filter.mp hx0E).2 b0 hb0, (Finset.mem_filter.mp hzE).2 b0 hb0])
  -- C in F3 gives ρ(y) = g
  have hrg_y : B.ρ B.y = B.g := by
    rcases (Finset.mem_filter.mp (hF3_mem B.C B.C_card hc_ge9)).2 with ⟨p, hpE, t, htU, hCeq, hfeq⟩
    have hp_x0 : p = B.x0 := by
      have hm : p ∈ B.C := by rw [hCeq]; simp
      rw [R4Split.C, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hq | hx | hy
      · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hpE).2 b0 hb0))
      · exact hx
      · exfalso; rw [hy] at hpE; simp [commonOutside, hpE] at hyU
    have ht_y : t = B.y := by
      have hm : t ∈ B.C := by rw [hCeq]; simp
      rw [R4Split.C, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hq | hx | hy
      · exfalso; rw [hq] at htU; simp [commonOutside] at htU
      · exfalso; rw [hx] at htU; simp [commonOutside, hx0E] at htU
      · exact hy
    rw [hp_x0, ht_y] at hfeq
    exact hfeq.symm
  -- ρ(z) < g and ρ(z) != 2, so ρ(z) = 3 and g = 4 = ρ(y)
  have hrz_lt_g : B.ρ B.z < B.g := by
    have hne : B.ρ B.z ≠ B.g := fun h => B.hyz (hU_dist_inj B.y hyU B.z hzU (hrg_y.trans h.symm))
    by_contra hge
    have hgt : B.g < B.ρ B.z := by omega
    rcases cost_spec B.δ B.q B.havoid B.P with ⟨wP, hwPlen, hwPav⟩
    change wP.length = B.g at hwPlen
    have hqz : OMA.S_sync_avoiding_word_2n_2.act B.δ wP B.z ≠ B.q := by
      intro heq
      have hd := dist_le_of_path B.δ B.q B.hstrong B.z wP heq
      change B.ρ B.z ≤ wP.length at hd
      omega
    have havC' : B.q ∉ img B.δ wP B.C' := by
      intro hqimg
      rcases Finset.mem_image.mp hqimg with ⟨s, hs, hsw⟩
      rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hwPav (Finset.mem_image.mpr ⟨B.q, Finset.mem_insert_self B.q _, hsw⟩)
      · exact hwPav (Finset.mem_image.mpr ⟨B.x0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hsw⟩)
      · exact hqz hsw
    have hle := cost_le_of_avoid B.δ B.q B.havoid B.C' wP havC'
    have hg_le5 : B.g ≤ 5 := le_trans (hE_rng B.x0 hx0E).2 (by omega)
    change B.l ≤ wP.length at hle
    omega
  have hrz_ne2 : B.ρ B.z ≠ 2 := by
    intro hrz2
    rcases dist_spec B.δ B.q B.hstrong B.z with ⟨wz, hwzlen, hwzz⟩
    change wz.length = B.ρ B.z at hwzlen
    have hqPw : B.q ∈ img B.δ wz B.P := by
      have h1 := cost_le_add_img B.δ B.q B.havoid B.P wz
      change B.g ≤ wz.length + B.f (img B.δ wz B.P) at h1
      exact B.mem_of_f_pos (by omega)
    have hqCw : B.q ∈ img B.δ wz B.C :=
      img_mono B.δ wz (by intro s hs; rw [R4Split.P] at hs; rw [R4Split.C]; simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢; rcases hs with rfl | rfl <;> simp) hqPw
    have himg : img B.δ wz B.S = img B.δ wz B.C := by
      rw [B.S_eq_ins_z, img_insert, hwzz, Finset.insert_eq_of_mem hqCw]
    have hle3 : (img B.δ wz B.S).card ≤ 3 := by
      rw [himg]; exact le_trans (card_img_le B.δ wz B.C) (by rw [B.C_card])
    have h1 := cost_le_add_img B.δ B.q B.havoid B.S wz
    have h2 := htriple_le11 (img B.δ wz B.S) hle3
    change B.D ≤ wz.length + B.f (img B.δ wz B.S) at h1
    omega
  have hry4 : B.ρ B.y = 4 := by have := hU_ge2 B.y hyU; have := hU_ge2 B.z hzU; omega
  have hrz3 : B.ρ B.z = 3 := by have := hU_ge2 B.y hyU; have := hU_ge2 B.z hzU; omega
  have hg4 : B.g = 4 := by omega
  -- P0 = P since both have cost 4
  have hxb0_E : B.δ B.q b0 ∈ commonFiber B.δ B.q := by
    rcases B.pair_ge2 {B.q, B.δ B.q b0}
      (Finset.card_pair hb0.symm) (by omega) with ⟨p0, hp0E, hp0eq⟩
    have hm : B.δ B.q b0 ∈ ({B.q, p0} : Finset (Fin B.n)) := by
      rw [← hp0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with hq | hp
    · exact False.elim (hb0 hq)
    · rw [Finset.mem_singleton.mp hp]; exact hp0E
  have hxb0_eq_x0 : B.δ B.q b0 = B.x0 :=
    hE_inj (B.δ B.q b0) hxb0_E B.x0 hx0E (by change B.f {B.q, B.δ B.q b0} = B.g; omega)
  have hP0_eq_P : ({B.q, B.δ B.q b0} : Finset (Fin B.n)) = B.P := by rw [hxb0_eq_x0]
  -- Shortest path from z ending in b0 forces c = 11
  rcases B.compress_via_z_mover hd1 b0 hb0 hP0_eq_P (by omega) (by omega) with ⟨y', hy'D⟩
  have hT'_ge11 : 11 ≤ B.f (insert y' B.P) := by omega
  have hT'_card : (insert y' B.P).card = 3 := by
    have hle : (insert y' B.P).card ≤ 3 := le_trans (Finset.card_insert_le y' B.P) (by rw [B.P_card])
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (insert y' B.P) (by omega)
    change B.f (insert y' B.P) ≤ B.h at hp
    omega
  rcases (Finset.mem_filter.mp (hF3_mem (insert y' B.P) hT'_card (by omega))).2 with
    ⟨p', hp'E, t', ht'U, hT'eq, hfp'⟩
  have hp'_x0 : p' = B.x0 := by
    have hx0_in : B.x0 ∈ insert y' B.P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hT'eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx0_in
    rcases hx0_in with hq | hp | ht
    · exact False.elim (B.hx0q hq)
    · exact hp.symm
    · exfalso; rw [← ht] at ht'U; simp [commonOutside, hx0E] at ht'U
  have ht'_y : t' = B.y := by
    rw [hp'_x0] at hfp'
    exact hU_dist_inj t' ht'U B.y hyU (by change B.g = B.ρ t' at hfp'; omega)
  have hT'_eq_C : insert y' B.P = B.C := by
    rw [hT'eq, hp'_x0, ht'_y]; rfl
  have hc11 : B.c = 11 := by
    have hle := htriple_le11 B.C (by rw [B.C_card])
    rw [hT'_eq_C] at hT'_ge11
    change B.c ≤ 11 at hle
    change 11 ≤ B.c at hT'_ge11
    omega
  -- l <= 7 by improved test
  have hl_le7 : B.l ≤ 7 := by
    by_cases hl7 : 7 ≤ B.l
    · rcases hTtest B.C' B.C'_card (by change B.h + 2 ≤ B.l; omega) with ⟨p, hpE, t, htU, hC'eq, _, _, himpr⟩
      have hp_x0 : p = B.x0 := by
        have hm : p ∈ B.C' := by rw [hC'eq]; simp
        rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hq | hx | hz
        · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hpE).2 b0 hb0))
        · exact hx
        · exfalso; rw [hz] at hpE; simp [commonOutside, hpE] at hzU
      have ht_z : t = B.z := by
        have hm : t ∈ B.C' := by rw [hC'eq]; simp
        rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with hq | hx | hz
        · exfalso; rw [hq] at htU; simp [commonOutside] at htU
        · exfalso; rw [hx] at htU; simp [commonOutside, hx0E] at htU
        · exact hz
      rw [hp_x0, ht_z] at himpr
      have h1 := himpr hd1 b0 hb0 (by change B.ρ B.z < B.g; omega)
      change B.l ≤ B.f {B.q, B.δ B.q b0} + B.ρ B.z at h1
      omega
    · omega
  -- Contradiction: y -> z in 1 step, while z in Fz and ball C 1 disjoint from Fz
  rcases exists_dist_pred B.δ B.q B.hstrong B.y (by change 0 < B.ρ B.y; omega) with ⟨d, hd_dist⟩
  change B.ρ (B.δ B.y d) = B.ρ B.y - 1 at hd_dist
  have hydU : B.δ B.y d ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 (B.δ B.y d) (by omega)
  have hyd_eq_z : B.δ B.y d = B.z := hU_dist_inj (B.δ B.y d) hydU B.z hzU (by omega)
  have hz_ballC1 : B.z ∈ ball B.δ B.C 1 := by
    rw [mem_ball_iff]
    exact ⟨B.y, by simp [R4Split.C], [d], by simp, by rw [act_singleton, hyd_eq_z]⟩
  have hz_Fz : B.z ∈ B.Fz := by
    have hsub := B.ballz_sub 0 (Nat.zero_le _) (by omega)
    rw [ball_zero] at hsub
    exact hsub (Finset.mem_singleton_self B.z)
  exact Finset.disjoint_left.mp (B.ballC_disj 1 (by omega)) hz_ballC1 hz_Fz

-- Subcase 6A: u >= 4 and s = g
private lemma R4Split.case_u_ge_four_s_eq_g (B : R4Split) (hu4 : 4 ≤ B.u)
    (wP : List (Fin B.k)) (hwPlen : wP.length = B.g)
    (_hwPav : B.q ∉ img B.δ wP B.P)
    (hyq_wP : OMA.S_sync_avoiding_word_2n_2.act B.δ wP B.y = B.q)
    (hzq_wP : OMA.S_sync_avoiding_word_2n_2.act B.δ wP B.z = B.q)
    (hg_ge : B.u - 1 ≤ B.g)
    (hry_eq : B.ρ B.y = B.g) (hrz_eq : B.ρ B.z = B.g) : False := by
  classical
  have hn8 := B.hn
  have hDge := B.D_ge
  have hu_def : B.u = B.n - B.h := rfl
  have hh_le := B.u_ge3_and_h_le.2
  -- The two shortest paths descend through the same distance levels.
  have descend {p : Fin B.n} (hp : B.ρ p = B.g)
      (endp : OMA.S_sync_avoiding_word_2n_2.act B.δ wP p = B.q) (i : ℕ) :
      B.ρ (OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i) p) = B.g-i := by
    have lo := dist_le_add_act B.δ B.q B.hstrong p (wP.take i)
    have hi := B.ρ_le_of_path (OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i) p)
      (wP.drop i) (by rwa [← act_append,List.take_append_drop])
    rw [List.length_take] at lo
    rw [List.length_drop] at hi
    change B.ρ p ≤ _ + B.ρ _ at lo
    omega
  have hyz_take : ∀ i : ℕ, i ≤ B.g →
      B.ρ (OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i) B.y) = B.g - i ∧
      B.ρ (OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i) B.z) = B.g - i := by
    intro i _
    exact ⟨descend hry_eq hyq_wP i,descend hrz_eq hzq_wP i⟩
  have hyz_ne : ∀ i : ℕ, i ≤ B.u - 2 →
      OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i) B.y ≠
      OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i) B.z := by
    intro i hi heq
    have h4 := (B.S_uncomp (wP.take i) (by rw [List.length_take]; omega)).2
    have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i)) (B.S : Set (Fin B.n)) :=
      injOn_of_card_img_eq B.δ (wP.take i) B.S (by rw [h4, B.S_card])
    exact B.hyz (hinj (by rw [B.hSeq]; simp) (by rw [B.hSeq]; simp) heq)
  -- Pack both paths up to the last level where the rank and the
  -- two-step lower bound on distance are still available.
  have h2u_le : ∀ b : Fin B.k, B.δ B.q b ≠ B.q →
      2 * (min (B.u - 1) (B.g - 1)) ≤ (moverOutside B.δ B.q b).card := by
    intro b hb
    let phi : Fin (min (B.u - 1) (B.g - 1)) × Bool → {x : Fin B.n // x ∈ moverOutside B.δ B.q b} := fun ⟨i, fl⟩ =>
      let p := if fl then OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i.val) B.y
               else OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take i.val) B.z
      ⟨p, B.mem_moverOutside_of_dist_ge2 b hb p (by
        have hd := hyz_take i.val (by omega)
        dsimp only [p]; split_ifs <;> omega)⟩
    have hphi_inj : Function.Injective phi := by
      intro ⟨i1, f1⟩ ⟨i2, f2⟩ hij
      have hv := congrArg Subtype.val hij
      dsimp only [phi] at hv
      have hd1 := hyz_take i1.val (by omega)
      have hd2 := hyz_take i2.val (by omega)
      have hi_eq : i1 = i2 := by
        have hreq : B.g - i1.val = B.g - i2.val := by
          cases f1 <;> cases f2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv <;>
            (have := congrArg B.ρ hv; omega)
        exact Fin.ext (by omega)
      subst hi_eq
      cases f1 <;> cases f2
      · rfl
      · exact False.elim ((hyz_ne i1.val (by omega)) hv.symm)
      · exact False.elim ((hyz_ne i1.val (by omega)) hv)
      · rfl
    have hle := Fintype.card_le_of_injective phi hphi_inj
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe] at hle
    omega
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  have hu_eq4 : B.u = 4 := by
    have h1 := h2u_le b0 hb0
    have h2 := (B.mover_v_le b0 hb0).2.1
    omega
  have hall_u : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → (moverOutside B.δ B.q b).card = B.u := by
    intro b hb
    have h1 := h2u_le b hb
    have h2 := (B.mover_v_le b hb).2.1
    omega
  have hg_eq3 : B.g = 3 := by
    have := h2u_le b0 hb0
    have := hall_u b0 hb0
    omega
  -- Now u = 4, v = 4 for all movers, g = 3, h >= 4
  have hh_ge4 : 4 ≤ B.h := by omega
  rcases B.triple_distance_test hall_u (by omega) with
    ⟨hEb_eq, hE_card, hU_card, hE_rng, hE_inj, hE_surj, hTtest⟩
  have hU_eq_mob : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverOutside B.δ B.q b = commonOutside B.δ B.q := by
    intro b hb; simp [moverOutside, commonOutside, hEb_eq b hb]
  -- U = {y, z, y1, z1} with distances 3, 3, 2, 2
  let y1 := OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take 1) B.y
  let z1 := OMA.S_sync_avoiding_word_2n_2.act B.δ (wP.take 1) B.z
  have hry1 : B.ρ y1 = 2 := by
    have h1 := (hyz_take 1 (by omega)).1; change B.ρ y1 = B.g - 1 at h1; omega
  have hrz1 : B.ρ z1 = 2 := by
    have h1 := (hyz_take 1 (by omega)).2; change B.ρ z1 = B.g - 1 at h1; omega
  have hy1z1 : y1 ≠ z1 := hyz_ne 1 (by omega)
  have hyU : B.y ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 B.y (by omega)
  have hzU : B.z ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 B.z (by omega)
  have hy1U : y1 ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 y1 (by omega)
  have hz1U : z1 ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 z1 (by omega)
  have hU_eq4 : commonOutside B.δ B.q = {B.y, B.z, y1, z1} := by
    have hsub : ({B.y, B.z, y1, z1} : Finset (Fin B.n)) ⊆ commonOutside B.δ B.q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hne_yy1 : B.y ≠ y1 := fun h => by rw [h] at hry_eq; omega
    have hne_yz1 : B.y ≠ z1 := fun h => by rw [h] at hry_eq; omega
    have hne_zy1 : B.z ≠ y1 := fun h => by rw [h] at hrz_eq; omega
    have hne_zz1 : B.z ≠ z1 := fun h => by rw [h] at hrz_eq; omega
    have hc4 : ({B.y, B.z, y1, z1} : Finset (Fin B.n)).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy1z1]
      · simp [hne_zy1, hne_zz1]
      · simp [B.hyz, hne_yy1, hne_yz1]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hU_rng : ∀ x ∈ commonOutside B.δ B.q, 2 ≤ B.ρ x ∧ B.ρ x ≤ 3 := by
    intro x hx
    rw [hU_eq4, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hd1 : ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q :=
    B.dist_one_mem_E_of_U_ge2 (fun x hx => (hU_rng x hx).1)
  -- T0 = img wP S has card <= 3 and cost >= D - 3 >= 2h + 3
  let T0 := img B.δ wP B.S
  have hT0_eq : T0 = insert B.q (img B.δ wP B.P) := by
    dsimp only [T0]
    rw [B.S_eq_ins_zyP, img_insert, img_insert, hzq_wP, hyq_wP, Finset.insert_idem]
  have hT0_le3 : T0.card ≤ 3 := by
    rw [hT0_eq]
    have h1 := Finset.card_insert_le B.q (img B.δ wP B.P)
    have h2 := card_img_le B.δ wP B.P
    rw [B.P_card] at h2
    omega
  have hT0_ge : 2 * B.h + 3 ≤ B.f T0 := by
    have h1 := cost_le_add_img B.δ B.q B.havoid B.S wP
    change B.D ≤ wP.length + B.f T0 at h1
    omega
  have hT0_card : T0.card = 3 := by
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid T0 (by omega)
    change B.f T0 ≤ B.h at hp
    omega
  -- c >= 2h + 2 via T0 -> img [a] T0 subset S
  have hc_ge : 2 * B.h + 2 ≤ B.c := by
    have hsub : img B.δ [B.a] T0 ⊆ B.S := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
      rw [act_singleton]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    have hle3 : (img B.δ [B.a] T0).card ≤ 3 := le_trans (card_img_le B.δ [B.a] T0) (by omega)
    have hssub : img B.δ [B.a] T0 ⊂ B.S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq, B.S_card] at hle3; omega⟩
    have h1 := B.proper_le_c _ hssub
    have h2 := cost_le_add_img B.δ B.q B.havoid T0 [B.a]
    simp only [List.length_singleton] at h2
    change B.f T0 ≤ 1 + B.f (img B.δ [B.a] T0) at h2
    omega
  -- Cb = img [b0] C costs >= 2h + 1, forcing f(P0) <= 3, hence h = 4 and f(P0) = 3
  let Cb := img B.δ [b0] B.C
  have hCb_ge : 2 * B.h + 1 ≤ B.f Cb := by
    have h1 := cost_le_add_img B.δ B.q B.havoid B.C [b0]
    simp only [List.length_singleton] at h1
    change B.c ≤ 1 + B.f Cb at h1
    omega
  have hCb3 : Cb.card = 3 := by
    have hle : Cb.card ≤ 3 := le_trans (card_img_le B.δ [b0] B.C) (by rw [B.C_card])
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid Cb (by omega)
    change B.f Cb ≤ B.h at hp
    omega
  have hxb0_Cb : B.δ B.q b0 ∈ Cb :=
    Finset.mem_image.mpr ⟨B.q, Finset.mem_insert_self B.q _, act_singleton B.δ b0 B.q⟩
  have hP0_ge : B.h - 1 ≤ B.f {B.q, B.δ B.q b0} :=
    cost_P0_ge B.δ B.q (by omega) B.havoid b0 hb0
  have hxb0_E : B.δ B.q b0 ∈ commonFiber B.δ B.q := by
    rcases B.pair_ge2 {B.q, B.δ B.q b0}
      (Finset.card_pair hb0.symm) (by omega) with ⟨p0, hp0E, hp0eq⟩
    have hm : B.δ B.q b0 ∈ ({B.q, p0} : Finset (Fin B.n)) := by
      rw [← hp0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with hq | hp
    · exact False.elim (hb0 hq)
    · rw [Finset.mem_singleton.mp hp]; exact hp0E
  rcases hTtest Cb hCb3 (by omega) with ⟨pC, hpCE, tC, htCU, hCbeq, hrtC_le, hrtC_lt, _⟩
  have hxb0_eq_pC : B.δ B.q b0 = pC := by
    rw [hCbeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hxb0_Cb
    rcases hxb0_Cb with hq | hp | ht
    · exact False.elim (hb0 hq)
    · exact hp
    · exfalso; rw [← ht] at htCU; simp [commonOutside, hxb0_E] at htCU
  have hrtC_le3 : B.ρ tC ≤ 3 := (hU_rng tC htCU).2
  have hfP0_le3 : B.f {B.q, B.δ B.q b0} ≤ 3 := by
    by_contra hgt3
    have h1 := hrtC_lt (by rw [← hxb0_eq_pC]; omega)
    omega
  have hh4 : B.h = 4 := by omega
  have hfP0_3 : B.f {B.q, B.δ B.q b0} = 3 := by omega
  -- Improved test: every triple of cost >= 7 is in F4 = { {q, p, t} | p in E, t in U, f({q,p}) = ρ(t) }
  let F4 : Finset (Finset (Fin B.n)) :=
    (Finset.univ : Finset (Finset (Fin B.n))).filter (fun X =>
      ∃ p ∈ commonFiber B.δ B.q, ∃ t ∈ commonOutside B.δ B.q,
        X = {B.q, p, t} ∧ B.f {B.q, p} = B.ρ t)
  have hF4_card : F4.card ≤ 4 := by
    let phi : Fin B.n → Finset (Fin B.n) := fun t =>
      if h : ∃ p ∈ commonFiber B.δ B.q, B.f {B.q, p} = B.ρ t then
        {B.q, Classical.choose h, t}
      else ∅
    have hsub : F4 ⊆ (commonOutside B.δ B.q).image phi := by
      intro X hX
      rcases (Finset.mem_filter.mp hX).2 with ⟨p, hpE, t, htU, rfl, hfeq⟩
      refine Finset.mem_image.mpr ⟨t, htU, ?_⟩
      have hex : ∃ p' ∈ commonFiber B.δ B.q, B.f {B.q, p'} = B.ρ t := ⟨p, hpE, hfeq⟩
      simp only [phi, dif_pos hex]
      have hp_eq : Classical.choose hex = p :=
        hE_inj _ (Classical.choose_spec hex).1 p hpE ((Classical.choose_spec hex).2.trans hfeq.symm)
      rw [hp_eq]
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by omega))
  have hF4_spec : ∀ Y ∈ F4, Y.card = 3 ∧ B.q ∈ Y := by
    intro Y hY
    rcases (Finset.mem_filter.mp hY).2 with ⟨p, hpE, t, htU, rfl, _⟩
    have hpq : p ≠ B.q := fun h => hb0 (h ▸ (Finset.mem_filter.mp hpE).2 b0 hb0)
    have htq : t ≠ B.q := fun h => by rw [h] at htU; simp [commonOutside] at htU
    have hpt : p ≠ t := fun h => by rw [← h] at htU; simp [commonOutside, hpE] at htU
    refine ⟨?_, Finset.mem_insert_self B.q _⟩
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hpt]
    · simp [hpq.symm, htq.symm]
  have hstay : ∀ w : List (Fin B.k), w.length ≤ 4 → img B.δ w T0 ∈ F4 := by
    intro w hw
    have hfw : 7 ≤ B.f (img B.δ w T0) := by
      have h1 := cost_le_add_img B.δ B.q B.havoid T0 w
      change B.f T0 ≤ w.length + B.f (img B.δ w T0) at h1
      omega
    have hw3 : (img B.δ w T0).card = 3 := by
      have hle := card_img_le B.δ w T0
      by_contra hne3
      have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ w T0) (by omega)
      change B.f (img B.δ w T0) ≤ B.h at hp
      omega
    rcases hTtest (img B.δ w T0) hw3 (by omega) with ⟨p, hpE, t, htU, hXeq, hrt_le, _, himpr⟩
    have hrt3 : B.ρ t ≤ 3 := (hU_rng t htU).2
    have hreq : B.f {B.q, p} = B.ρ t := by
      by_contra hne
      have h1 := himpr hd1 b0 hb0 (by omega)
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpE, t, htU, hXeq, hreq⟩
  have hspan := triple_family_span_bound B.δ B.q B.havoid T0 hT0_card F4 hF4_spec 4 hstay
  omega

-- Subcase 6B-i: u = 4, s = 4, g = 5
private lemma R4Split.case_u4_s4 (B : R4Split) (hu4 : B.u = 4)
    (hall_u : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → (moverOutside B.δ B.q b).card = B.u)
    (hx0E : B.x0 ∈ commonFiber B.δ B.q)
    (hyU : B.y ∈ commonOutside B.δ B.q) (hzU : B.z ∈ commonOutside B.δ B.q)
    (hg5 : B.g = 5) (hry5 : B.ρ B.y = 5) (hrz4 : B.ρ B.z = 4)
    (hl_le : B.l ≤ B.h + 4) (hc_ge : 2 * B.n - 7 ≤ B.c) : False := by
  classical
  have hn8 := B.hn
  have hDge := B.D_ge
  have hcb := B.c_bounds
  have hu_def : B.u = B.n - B.h := rfl
  have hh_le := B.u_ge3_and_h_le.2
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  rcases B.triple_distance_test hall_u (by omega) with
    ⟨hEb_eq, hE_card, hU_card, hE_rng, hE_inj, hE_surj, hTtest⟩
  have hU_eq_mob : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverOutside B.δ B.q b = commonOutside B.δ B.q := by
    intro b hb; simp [moverOutside, commonOutside, hEb_eq b hb]
  obtain ⟨rng,hU_dist_inj⟩ := B.outside_levels b0 hb0 5 (hU_eq_mob b0 hb0)
    (by omega) B.y hry5
  have hU_ge2 := fun x hx => (rng x hx).1
  have hd1 : ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q :=
    B.dist_one_mem_E_of_U_ge2 hU_ge2
  -- y reaches z in 1 step, so r < 1 (i.e. c < max h l + 3)
  rcases exists_dist_pred B.δ B.q B.hstrong B.y (by change 0 < B.ρ B.y; omega) with ⟨d, hd_dist⟩
  change B.ρ (B.δ B.y d) = B.ρ B.y - 1 at hd_dist
  have hydU : B.δ B.y d ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 (B.δ B.y d) (by omega)
  have hyd_eq_z : B.δ B.y d = B.z := hU_dist_inj (B.δ B.y d) hydU B.z hzU (by omega)
  have hr_lt1 : B.c < max B.h B.l + 3 := by
    by_contra hge
    have hz_ballC1 : B.z ∈ ball B.δ B.C 1 := by
      rw [mem_ball_iff]
      exact ⟨B.y, by simp [R4Split.C], [d], by simp, by rw [act_singleton, hyd_eq_z]⟩
    have hz_Fz : B.z ∈ B.Fz := by
      have hsub := B.ballz_sub 0 (Nat.zero_le _) (by omega)
      rw [ball_zero] at hsub
      exact hsub (Finset.mem_singleton_self B.z)
    exact Finset.disjoint_left.mp (B.ballC_disj 1 (by omega)) hz_ballC1 hz_Fz
  -- Since g = 5 <= h <= 6 and 2h + 1 = 2n - 7 <= c < l + 3 <= h + 7, force h = 5, n = 9, c = 11, l = 9
  have hh_ge5 : 5 ≤ B.h := by have := (hE_rng B.x0 hx0E).2; change B.g ≤ B.h at this; omega
  have hl_gt_h : B.h < B.l := B.l_gt_h (by omega)
  have hh5 : B.h = 5 := by omega
  have hn9 : B.n = 9 := by omega
  have hc11 : B.c = 11 := by omega
  have hl9 : B.l = 9 := by omega
  -- Improved test on C' (cost 9) forces f(P0) = 5, so δ q b0 = x0 and P0 = P
  rcases hTtest B.C' B.C'_card (by change B.h + 2 ≤ B.l; omega) with ⟨p, hpE, t, htU, hC'eq, _, _, himpr⟩
  have hp_x0 : p = B.x0 := by
    have hm : p ∈ B.C' := by rw [hC'eq]; simp
    rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hq | hx | hz
    · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hpE).2 b0 hb0))
    · exact hx
    · exfalso; rw [hz] at hpE; simp [commonOutside, hpE] at hzU
  have ht_z : t = B.z := by
    have hm : t ∈ B.C' := by rw [hC'eq]; simp
    rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hq | hx | hz
    · exfalso; rw [hq] at htU; simp [commonOutside] at htU
    · exfalso; rw [hx] at htU; simp [commonOutside, hx0E] at htU
    · exact hz
  rw [hp_x0, ht_z] at himpr
  have hfP0_ge5 : 5 ≤ B.f {B.q, B.δ B.q b0} := by
    have h1 := himpr hd1 b0 hb0 (by change B.ρ B.z < B.g; omega)
    change B.l ≤ B.f {B.q, B.δ B.q b0} + B.ρ B.z at h1
    omega
  have hxb0_E : B.δ B.q b0 ∈ commonFiber B.δ B.q := by
    rcases B.pair_ge2 {B.q, B.δ B.q b0}
      (Finset.card_pair hb0.symm) (by omega) with ⟨p0, hp0E, hp0eq⟩
    have hm : B.δ B.q b0 ∈ ({B.q, p0} : Finset (Fin B.n)) := by
      rw [← hp0eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rcases Finset.mem_insert.mp hm with hq | hp
    · exact False.elim (hb0 hq)
    · rw [Finset.mem_singleton.mp hp]; exact hp0E
  have hfP0_le5 : B.f {B.q, B.δ B.q b0} ≤ 5 := (hE_rng _ hxb0_E).2.trans (by omega)
  have hxb0_eq_x0 : B.δ B.q b0 = B.x0 :=
    hE_inj _ hxb0_E B.x0 hx0E (by change B.f {B.q, B.δ B.q b0} = B.g; omega)
  have hP0_eq_P : ({B.q, B.δ B.q b0} : Finset (Fin B.n)) = B.P := by rw [hxb0_eq_x0]
  -- Shortest path of length 4 from z ending in b0 yields insert y' P of cost >= 12, which must be C (cost 11)
  rcases B.compress_via_z_mover hd1 b0 hb0 hP0_eq_P (by omega) (by omega) with ⟨y', hy'D⟩
  have hT'_ge12 : 12 ≤ B.f (insert y' B.P) := by omega
  have hT'_card : (insert y' B.P).card = 3 := by
    have hle : (insert y' B.P).card ≤ 3 := le_trans (Finset.card_insert_le y' B.P) (by rw [B.P_card])
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid (insert y' B.P) (by omega)
    change B.f (insert y' B.P) ≤ B.h at hp
    omega
  rcases hTtest (insert y' B.P) hT'_card (by omega) with ⟨p', hp'E, t', ht'U, hT'eq, hrt'_le, hrt'_lt, _⟩
  have hp'_x0 : p' = B.x0 := by
    have hx0_in : B.x0 ∈ insert y' B.P := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hT'eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx0_in
    rcases hx0_in with hq | hp | ht
    · exact False.elim (B.hx0q hq)
    · exact hp.symm
    · exfalso; rw [← ht] at ht'U; simp [commonOutside, hx0E] at ht'U
  rw [hp'_x0] at hrt'_le hrt'_lt
  change B.ρ t' ≤ B.g at hrt'_le
  have hrt'_5 : B.ρ t' = 5 := by
    by_contra hne5
    have h1 := hrt'_lt (by change B.ρ t' < B.g; omega)
    omega
  have ht'_y : t' = B.y := hU_dist_inj t' ht'U B.y hyU (by omega)
  have hT'_eq_C : insert y' B.P = B.C := by rw [hT'eq, hp'_x0, ht'_y]; rfl
  rw [hT'_eq_C] at hT'_ge12
  change 12 ≤ B.c at hT'_ge12
  omega

-- Subcase 6B-ii: u = 4, s = 3
private lemma R4Split.case_u4_s3 (B : R4Split) (hu4 : B.u = 4)
    (hall_u : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → (moverOutside B.δ B.q b).card = B.u)
    (hx0E : B.x0 ∈ commonFiber B.δ B.q)
    (hyU : B.y ∈ commonOutside B.δ B.q) (hzU : B.z ∈ commonOutside B.δ B.q)
    (hg_ge4 : 4 ≤ B.g) (hg_le5 : B.g ≤ 5) (hry_g : B.ρ B.y = B.g) (hrz3 : B.ρ B.z = 3)
    (hl_le : B.l ≤ B.h + 3) (hc_ge : 2 * B.n - 6 ≤ B.c) : False := by
  classical
  have hn8 := B.hn
  have hDge := B.D_ge
  have hcb := B.c_bounds
  have hu_def : B.u = B.n - B.h := rfl
  have hh_le := B.u_ge3_and_h_le.2
  have hh_ge4 : 4 ≤ B.h := by omega
  have hl_gt_h : B.h < B.l := B.l_gt_h (by omega)
  have hr_ge1 : 1 + max B.h B.l + 2 ≤ B.c := by omega
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  rcases B.triple_distance_test hall_u (by omega) with
    ⟨hEb_eq, hE_card, hU_card, hE_rng, hE_inj, hE_surj, hTtest⟩
  have hU_eq_mob : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverOutside B.δ B.q b = commonOutside B.δ B.q := by
    intro b hb; simp [moverOutside, commonOutside, hEb_eq b hb]
  -- Disjoint radius-1 balls from y and z lie in U and partition U
  have hby1_sub_U : ball B.δ {B.y} 1 ⊆ commonOutside B.δ B.q := by
    intro x hx
    rw [mem_ball_iff] at hx
    rcases hx with ⟨p, hp, w, hw, rfl⟩
    rw [Finset.mem_singleton.mp hp]
    have hd := dist_le_add_act B.δ B.q B.hstrong B.y w
    change B.ρ B.y ≤ w.length + B.ρ _ at hd
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 _ (by omega)
  have hbz1_sub_U : ball B.δ {B.z} 1 ⊆ commonOutside B.δ B.q := by
    intro x hx
    rw [mem_ball_iff] at hx
    rcases hx with ⟨p, hp, w, hw, rfl⟩
    rw [Finset.mem_singleton.mp hp]
    have hd := dist_le_add_act B.δ B.q B.hstrong B.z w
    change B.ρ B.z ≤ w.length + B.ρ _ at hd
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 _ (by omega)
  have hby1_disj_Fz : Disjoint (ball B.δ {B.y} 1) B.Fz := by
    have hsub : ball B.δ {B.y} 1 ⊆ ball B.δ B.C 1 := by
      intro x hx; rw [mem_ball_iff] at hx ⊢
      rcases hx with ⟨p, hp, w, hw, rfl⟩
      rw [Finset.mem_singleton.mp hp]
      exact ⟨B.y, by simp [R4Split.C], w, hw, rfl⟩
    exact Finset.disjoint_of_subset_left hsub (B.ballC_disj 1 hr_ge1)
  have hbz1_sub_Fz : ball B.δ {B.z} 1 ⊆ B.Fz := B.ballz_sub 1 (by omega) hr_ge1
  have hbyz_disj : Disjoint (ball B.δ {B.y} 1) (ball B.δ {B.z} 1) :=
    Finset.disjoint_of_subset_right hbz1_sub_Fz hby1_disj_Fz
  have hby1_ge2 : 2 ≤ (ball B.δ {B.y} 1).card := by
    have := ball_growth B.δ B.hstrong {B.y} (Finset.singleton_nonempty B.y) 1
    simp only [Finset.card_singleton] at this; omega
  have hbz1_ge2 : 2 ≤ (ball B.δ {B.z} 1).card := by
    have := ball_growth B.δ B.hstrong {B.z} (Finset.singleton_nonempty B.z) 1
    simp only [Finset.card_singleton] at this; omega
  have hU_union : ball B.δ {B.y} 1 ∪ ball B.δ {B.z} 1 = commonOutside B.δ B.q := by
    have hsub := Finset.union_subset hby1_sub_U hbz1_sub_U
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hbyz_disj] at hc
    exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_union_of_disjoint hbyz_disj]; omega)
  have hby1_card : (ball B.δ {B.y} 1).card = 2 := by
    have := congrArg Finset.card hU_union
    rw [Finset.card_union_of_disjoint hbyz_disj] at this; omega
  have hbz1_card : (ball B.δ {B.z} 1).card = 2 := by
    have := congrArg Finset.card hU_union
    rw [Finset.card_union_of_disjoint hbyz_disj] at this; omega
  -- Name y' = δ y d (dist g-1) and t = δ z cz (dist 2)
  rcases exists_dist_pred B.δ B.q B.hstrong B.y (by change 0 < B.ρ B.y; omega) with ⟨d, hd_dist⟩
  let y' := B.δ B.y d
  have hry' : B.ρ y' = B.g - 1 := by change B.ρ y' = B.ρ B.y - 1 at hd_dist; omega
  have hy'_in : y' ∈ ball B.δ {B.y} 1 := by
    rw [mem_ball_iff]; exact ⟨B.y, Finset.mem_singleton_self B.y, [d], by simp, act_singleton B.δ d B.y⟩
  have hy_in : B.y ∈ ball B.δ {B.y} 1 := by
    rw [mem_ball_iff]; exact ⟨B.y, Finset.mem_singleton_self B.y, [], by simp, rfl⟩
  have hy_ne_y' : B.y ≠ y' := fun h => by rw [h] at hry_g; omega
  have hby1_eq : ball B.δ {B.y} 1 = {B.y, y'} := by
    have hsub : ({B.y, y'} : Finset (Fin B.n)) ⊆ ball B.δ {B.y} 1 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hy_in
      · rw [Finset.mem_singleton.mp hx]; exact hy'_in
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hy_ne_y']; omega)).symm
  rcases exists_dist_pred B.δ B.q B.hstrong B.z (by change 0 < B.ρ B.z; omega) with ⟨cz, hcz_dist⟩
  let t := B.δ B.z cz
  have hrt : B.ρ t = 2 := by change B.ρ t = B.ρ B.z - 1 at hcz_dist; omega
  have ht_in : t ∈ ball B.δ {B.z} 1 := by
    rw [mem_ball_iff]; exact ⟨B.z, Finset.mem_singleton_self B.z, [cz], by simp, act_singleton B.δ cz B.z⟩
  have hz_in : B.z ∈ ball B.δ {B.z} 1 := by
    rw [mem_ball_iff]; exact ⟨B.z, Finset.mem_singleton_self B.z, [], by simp, rfl⟩
  have hz_ne_t : B.z ≠ t := fun h => by rw [h] at hrz3; omega
  have hbz1_eq : ball B.δ {B.z} 1 = {B.z, t} := by
    have hsub : ({B.z, t} : Finset (Fin B.n)) ⊆ ball B.δ {B.z} 1 := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hz_in
      · rw [Finset.mem_singleton.mp hx]; exact ht_in
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hz_ne_t]; omega)).symm
  have hU_eq : commonOutside B.δ B.q = {B.y, y', B.z, t} := by
    rw [← hU_union, hby1_eq, hbz1_eq]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
  have hU_ge2 : ∀ x ∈ commonOutside B.δ B.q, 2 ≤ B.ρ x := by
    intro x hx
    rw [hU_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hd1 : ∀ x : Fin B.n, B.ρ x = 1 → x ∈ commonFiber B.δ B.q :=
    B.dist_one_mem_E_of_U_ge2 hU_ge2
  -- Next step from y' via e lands in Fz, forcing r < 2, hence h = g = 4, n = 8, c = 10, l = 7, kk >= 2
  rcases exists_dist_pred B.δ B.q B.hstrong y' (by change 0 < B.ρ y'; omega) with ⟨e, he_dist⟩
  change B.ρ (B.δ y' e) = B.ρ y' - 1 at he_dist
  have hy'e_U : B.δ y' e ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 (B.δ y' e) (by omega)
  have hy'e_Fz : B.δ y' e ∈ B.Fz := by
    rw [hU_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy'e_U
    rcases hy'e_U with h1 | h2 | h3 | h4
    · exfalso; rw [h1] at he_dist; omega
    · exfalso; rw [h2] at he_dist; omega
    · rw [h3]; exact hbz1_sub_Fz hz_in
    · rw [h4]; exact hbz1_sub_Fz ht_in
  have hr_lt2 : B.c < 2 + max B.h B.l + 2 := by
    by_contra hge
    have hmem : B.δ y' e ∈ ball B.δ B.C 2 := by
      rw [mem_ball_iff]
      exact ⟨B.y, by simp [R4Split.C], [d, e], by simp, by simp [act_cons, act_nil, y']⟩
    exact Finset.disjoint_left.mp (B.ballC_disj 2 (by omega)) hmem hy'e_Fz
  have hh4 : B.h = 4 := by omega
  have hn8_eq : B.n = 8 := by omega
  have hc10 : B.c = 10 := by omega
  have hl7 : B.l = 7 := by omega
  have hg4 : B.g = 4 := by have := (hE_rng B.x0 hx0E).2; change B.g ≤ B.h at this; omega
  have hkk2 : 2 ≤ B.kk := by omega
  have hy'e_t : B.δ y' e = t := by
    rw [hU_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy'e_U
    rcases hy'e_U with h1 | h2 | h3 | h4
    · exfalso; rw [h1] at he_dist; omega
    · exfalso; rw [h2] at he_dist; omega
    · exfalso; rw [h3] at he_dist; omega
    · exact h4
  -- Cd = {q, p3, y'} with p3 in E, f({q, p3}) = 3, img [d] P = {q, p3}
  let Cd := img B.δ [d] B.C
  have hCd_ge9 : 9 ≤ B.f Cd := by
    have h1 := cost_le_add_img B.δ B.q B.havoid B.C [d]
    simp only [List.length_singleton] at h1
    change B.c ≤ 1 + B.f Cd at h1; omega
  have hCd3 : Cd.card = 3 := by
    have hle : Cd.card ≤ 3 := le_trans (card_img_le B.δ [d] B.C) (by rw [B.C_card])
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid Cd (by omega)
    change B.f Cd ≤ B.h at hp; omega
  rcases hTtest Cd hCd3 (by omega) with ⟨p3, hp3E, t1, ht1U, hCdeq, hrt1_le, hrt1_lt, _⟩
  have hy'_Cd : y' ∈ Cd := Finset.mem_image.mpr ⟨B.y, by simp [R4Split.C], act_singleton B.δ d B.y⟩
  have hy'_U : y' ∈ commonOutside B.δ B.q := hby1_sub_U hy'_in
  have ht1_eq_y' : t1 = y' := by
    rw [hCdeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy'_Cd
    rcases hy'_Cd with hq | hp | ht
    · exfalso; rw [hq] at hy'_U; simp [commonOutside] at hy'_U
    · exfalso; rw [hp] at hy'_U; simp [commonOutside, hp3E] at hy'_U
    · exact ht.symm
  rw [ht1_eq_y'] at hCdeq hrt1_le hrt1_lt
  have hfp3_3 : B.f {B.q, p3} = 3 := by
    have hle4 : B.f {B.q, p3} ≤ 4 := (hE_rng p3 hp3E).2.trans (by omega)
    by_contra hne3
    have h1 := hrt1_lt (by omega)
    omega
  have hPd_eq : img B.δ [d] B.P = {B.q, p3} := by
    have hge3 : 3 ≤ B.f (img B.δ [d] B.P) := by
      have h1 := cost_le_add_img B.δ B.q B.havoid B.P [d]
      simp only [List.length_singleton] at h1
      change B.g ≤ 1 + B.f (img B.δ [d] B.P) at h1; omega
    have hcard2 : (img B.δ [d] B.P).card = 2 := by
      have hle : (img B.δ [d] B.P).card ≤ 2 := le_trans (card_img_le B.δ [d] B.P) (by rw [B.P_card])
      by_contra hne2
      have hq' : B.q ∈ img B.δ [d] B.P := B.mem_of_f_pos (by omega)
      have hav : B.q ∉ img B.δ [b0] (img B.δ [d] B.P) := by
        intro hq''
        rcases Finset.mem_image.mp hq'' with ⟨x, hx, hxb⟩
        have hxq : x = B.q := Finset.card_le_one.mp (by omega) x hx B.q hq'
        rw [act_singleton, hxq] at hxb; exact hb0 hxb
      have h1 := cost_le_of_avoid B.δ B.q B.havoid _ [b0] hav
      simp only [List.length_singleton] at h1; change B.f (img B.δ [d] B.P) ≤ 1 at h1; omega
    rcases B.pair_ge2 (img B.δ [d] B.P) hcard2 (by omega) with
      ⟨p', hp'E, hP'eq⟩
    have hsub : img B.δ [d] B.P ⊆ Cd := img_mono B.δ [d] (by
      intro x hx; rw [R4Split.P] at hx; rw [R4Split.C]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> simp)
    have hp'_in : p' ∈ Cd := hsub (by rw [hP'eq]; simp)
    rw [hCdeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp'_in
    rcases hp'_in with hq | hp | hy'
    · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hp'E).2 b0 hb0))
    · rw [hP'eq, hp]
    · exfalso; rw [hy'] at hp'E; simp [commonOutside, hp'E] at hy'_U
  -- Cde = {q, p2, t} with p2 in E, f({q, p2}) = 2
  let Cde := img B.δ [e] Cd
  have hCde_ge8 : 8 ≤ B.f Cde := by
    have h1 := cost_le_add_img B.δ B.q B.havoid Cd [e]
    simp only [List.length_singleton] at h1
    change B.f Cd ≤ 1 + B.f Cde at h1; omega
  have hCde3 : Cde.card = 3 := by
    have hle : Cde.card ≤ 3 := le_trans (card_img_le B.δ [e] Cd) (by omega)
    by_contra hne3
    have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid Cde (by omega)
    change B.f Cde ≤ B.h at hp; omega
  rcases hTtest Cde hCde3 (by omega) with ⟨p2, hp2E, t2, ht2U, hCdeeq, hrt2_le, hrt2_lt, _⟩
  have ht_Cde : t ∈ Cde := Finset.mem_image.mpr ⟨y', hy'_Cd, by rw [act_singleton, hy'e_t]⟩
  have ht_U : t ∈ commonOutside B.δ B.q := hbz1_sub_U ht_in
  have ht2_eq_t : t2 = t := by
    rw [hCdeeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht_Cde
    rcases ht_Cde with hq | hp | ht
    · exfalso; rw [hq] at ht_U; simp [commonOutside] at ht_U
    · exfalso; rw [hp] at ht_U; simp [commonOutside, hp2E] at ht_U
    · exact ht.symm
  rw [ht2_eq_t] at hCdeeq hrt2_le hrt2_lt
  have hfp2_2 : B.f {B.q, p2} = 2 := by
    have hge2 := (hE_rng p2 hp2E).1
    by_contra hne2
    have h1 := hrt2_lt (by omega)
    omega
  -- E = {x0, p3, p2}
  have hE_eq3 : commonFiber B.δ B.q = {B.x0, p3, p2} := by
    have hsub : ({B.x0, p3, p2} : Finset (Fin B.n)) ⊆ commonFiber B.δ B.q := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hne1 : B.x0 ≠ p3 := fun h => by
      have : B.f {B.q, B.x0} = B.f {B.q, p3} := by rw [h]
      change B.g = B.f {B.q, p3} at this; omega
    have hne2 : B.x0 ≠ p2 := fun h => by
      have : B.f {B.q, B.x0} = B.f {B.q, p2} := by rw [h]
      change B.g = B.f {B.q, p2} at this; omega
    have hne3 : p3 ≠ p2 := fun h => by
      have : B.f {B.q, p3} = B.f {B.q, p2} := by rw [h]
      omega
    have hc3 : ({B.x0, p3, p2} : Finset (Fin B.n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne3]
      · simp [hne1, hne2]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Claim: a sends all of insert q E into P = {q, x0}
  have ha_pair_P : ∀ X : Finset (Fin B.n), X.card = 2 → 3 ≤ B.f X → img B.δ [B.a] X = B.P := by
    intro X hX2 hXf3
    have hge2 : 2 ≤ B.f (img B.δ [B.a] X) := by
      have h1 := B.f_le_add_img X [B.a]
      simp only [List.length_singleton] at h1; omega
    have hcard2 : (img B.δ [B.a] X).card = 2 := by
      have hle : (img B.δ [B.a] X).card ≤ 2 := le_trans (card_img_le B.δ [B.a] X) (by omega)
      by_contra hne2
      have hq' : B.q ∈ img B.δ [B.a] X := B.mem_of_f_pos (by omega)
      have hav : B.q ∉ img B.δ [b0] (img B.δ [B.a] X) := by
        intro hq''
        rcases Finset.mem_image.mp hq'' with ⟨x, hx, hxb⟩
        have hxq : x = B.q := Finset.card_le_one.mp (by omega) x hx B.q hq'
        rw [act_singleton, hxq] at hxb; exact hb0 hxb
      have h1 := cost_le_of_avoid B.δ B.q B.havoid _ [b0] hav
      simp only [List.length_singleton] at h1; change B.f (img B.δ [B.a] X) ≤ 1 at h1; omega
    rcases B.pair_ge2 (img B.δ [B.a] X) hcard2 hge2 with
      ⟨p', hp'E, hP'eq⟩
    have hp'_S : p' ∈ B.S := by
      have hm : p' ∈ img B.δ [B.a] X := by rw [hP'eq]; simp
      rcases Finset.mem_image.mp hm with ⟨s, _, rfl⟩
      rw [act_singleton]; exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
    rw [B.hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp'_S
    rcases hp'_S with hq | hx | hy | hz
    · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hp'E).2 b0 hb0))
    · rw [hP'eq, hx]
    · exfalso; rw [hy] at hp'E; simp [commonOutside, hp'E] at hyU
    · exfalso; rw [hz] at hp'E; simp [commonOutside, hp'E] at hzU
  have ha_P : img B.δ [B.a] B.P = B.P := ha_pair_P B.P B.P_card (by change 3 ≤ B.g; omega)
  have ha_P3 : img B.δ [B.a] {B.q, p3} = B.P := by
    have hp3q : p3 ≠ B.q := fun h => hb0 (h ▸ (Finset.mem_filter.mp hp3E).2 b0 hb0)
    exact ha_pair_P {B.q, p3} (Finset.card_pair hp3q.symm) (by omega)
  have ha_p2 : B.δ p2 B.a ∈ B.P := by
    let Cdea := img B.δ [B.a] Cde
    have hCdea_ge7 : 7 ≤ B.f Cdea := by
      have h1 := cost_le_add_img B.δ B.q B.havoid Cde [B.a]
      simp only [List.length_singleton] at h1; change B.f Cde ≤ 1 + B.f Cdea at h1; omega
    have hCdea3 : Cdea.card = 3 := by
      have hle : Cdea.card ≤ 3 := le_trans (card_img_le B.δ [B.a] Cde) (by omega)
      by_contra hne3
      have hp := cost_le_maxPair B.δ B.q (by omega) B.havoid Cdea (by omega)
      change B.f Cdea ≤ B.h at hp; omega
    have hsubS : Cdea ⊆ B.S := by
      intro s hs; rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
      rw [act_singleton]; exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    have hta : B.δ t B.a = B.z := (Finset.mem_filter.mp (hbz1_sub_Fz ht_in)).2
    have hz_in_Cdea : B.z ∈ Cdea :=
      Finset.mem_image.mpr ⟨t, by rw [hCdeeq]; simp, by rw [act_singleton, hta]⟩
    have hq_in_Cdea : B.q ∈ Cdea := B.mem_of_f_pos (by omega)
    rcases hTtest Cdea hCdea3 (by omega) with ⟨p', hp'E, _, _, hCdeaeq, _, _, _⟩
    have hx0_in_Cdea : B.x0 ∈ Cdea := by
      have hp'_S : p' ∈ B.S := hsubS (by rw [hCdeaeq]; simp)
      rw [B.hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp'_S
      rcases hp'_S with hq | hx | hy | hz
      · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hp'E).2 b0 hb0))
      · rw [← hx, hCdeaeq]; simp
      · exfalso; rw [hy] at hp'E; simp [commonOutside, hp'E] at hyU
      · exfalso; rw [hz] at hp'E; simp [commonOutside, hp'E] at hzU
    have hCdea_eq_C' : Cdea = B.C' := by
      have hsub : B.C' ⊆ Cdea := by
        intro s hs; rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> assumption
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [B.C'_card]; omega)).symm
    have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act B.δ [B.a]) (Cde : Set (Fin B.n)) :=
      injOn_of_card_img_eq B.δ [B.a] Cde (by change Cdea.card = Cde.card; omega)
    have hp2_ne_t : p2 ≠ t := fun h => by rw [← h] at ht_U; simp [commonOutside, hp2E] at ht_U
    have hp2a_ne_z : B.δ p2 B.a ≠ B.z := by
      intro heq
      exact hp2_ne_t (hinj (by rw [hCdeeq]; simp) (by rw [hCdeeq]; simp) (by simp [act_singleton, heq, hta]))
    have hp2a_in : B.δ p2 B.a ∈ B.C' := by
      rw [← hCdea_eq_C']; exact Finset.mem_image.mpr ⟨p2, by rw [hCdeeq]; simp, act_singleton B.δ B.a p2⟩
    rw [R4Split.C', Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp2a_in
    rcases hp2a_in with hq | hx | hz
    · rw [hq]; exact Finset.mem_insert_self B.q _
    · rw [hx]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact False.elim (hp2a_ne_z hz)
  have ha_qE_P : ∀ s ∈ insert B.q (commonFiber B.δ B.q), B.δ s B.a ∈ B.P := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hsE
    · rw [← ha_P]; exact Finset.mem_image.mpr ⟨B.q, Finset.mem_insert_self B.q _, act_singleton B.δ B.a B.q⟩
    · rw [hE_eq3, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hsE
      rcases hsE with h1 | h2 | h3
      · rw [h1, ← ha_P]; exact Finset.mem_image.mpr ⟨B.x0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), act_singleton B.δ B.a B.x0⟩
      · rw [h2, ← ha_P3]; exact Finset.mem_image.mpr ⟨p3, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), act_singleton B.δ B.a p3⟩
      · rw [h3]; exact ha_p2
  -- Split on zd = δ z d in {z, t}
  have hzd_in : B.δ B.z d ∈ ({B.z, t} : Finset (Fin B.n)) := by
    rw [← hbz1_eq, mem_ball_iff]
    exact ⟨B.z, Finset.mem_singleton_self B.z, [d], by simp, act_singleton B.δ d B.z⟩
  rcases Finset.mem_insert.mp hzd_in with hzd_z | hzd_t
  · -- zd = z: both y and z go to z under [d, e, a], contradicting eq1a [d, e]
    have hy_dea : OMA.S_sync_avoiding_word_2n_2.act B.δ ([d, e] ++ [B.a]) B.y = B.z := by
      simp only [act_append, act_cons, act_nil]
      change B.δ (B.δ y' e) B.a = B.z
      rw [hy'e_t]
      exact (Finset.mem_filter.mp (hbz1_sub_Fz ht_in)).2
    have hz_dea : OMA.S_sync_avoiding_word_2n_2.act B.δ ([d, e] ++ [B.a]) B.z = B.z := by
      simp only [act_append, act_cons, act_nil, hzd_z]
      have hze : B.δ B.z e ∈ ball B.δ {B.z} 1 := by
        rw [mem_ball_iff]; exact ⟨B.z, Finset.mem_singleton_self B.z, [e], by simp, act_singleton B.δ e B.z⟩
      exact (Finset.mem_filter.mp (hbz1_sub_Fz hze)).2
    have heq := B.eq1a [d, e] (by simp; omega)
    have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act B.δ ([d, e] ++ [B.a])) (B.S : Set (Fin B.n)) :=
      injOn_of_card_img_eq B.δ ([d, e] ++ [B.a]) B.S (by rw [heq])
    exact B.hyz (hinj (by rw [B.hSeq]; simp) (by rw [B.hSeq]; simp) (hy_dea.trans hz_dea.symm))
  · -- zd = t: take b' with ρ(δ t b') = 1, then Sdb'a has card <= 3, contradicting eq1a [d, b']
    rw [Finset.mem_singleton] at hzd_t
    rcases exists_dist_pred B.δ B.q B.hstrong t (by change 0 < B.ρ t; omega) with ⟨b', hb'_dist⟩
    change B.ρ (B.δ t b') = B.ρ t - 1 at hb'_dist
    have htb'_E : B.δ t b' ∈ commonFiber B.δ B.q := hd1 (B.δ t b') (by omega)
    have hP3b'_sub : img B.δ [b'] {B.q, p3} ⊆ insert B.q (commonFiber B.δ B.q) := by
      have hge2 : 2 ≤ B.f (img B.δ [b'] {B.q, p3}) := by
        have h1 := B.f_le_add_img {B.q, p3} [b']
        simp only [List.length_singleton] at h1; omega
      have hcard2 : (img B.δ [b'] {B.q, p3}).card = 2 := by
        have hle : (img B.δ [b'] {B.q, p3}).card ≤ 2 :=
          le_trans (card_img_le B.δ [b'] {B.q, p3}) Finset.card_le_two
        by_contra hne2
        have hq' : B.q ∈ img B.δ [b'] {B.q, p3} := B.mem_of_f_pos (by omega)
        have hav : B.q ∉ img B.δ [b0] (img B.δ [b'] {B.q, p3}) := by
          intro hq''
          rcases Finset.mem_image.mp hq'' with ⟨x, hx, hxb⟩
          have hxq : x = B.q := Finset.card_le_one.mp (by omega) x hx B.q hq'
          rw [act_singleton, hxq] at hxb; exact hb0 hxb
        have h1 := cost_le_of_avoid B.δ B.q B.havoid _ [b0] hav
        simp only [List.length_singleton] at h1; change B.f (img B.δ [b'] {B.q, p3}) ≤ 1 at h1; omega
      rcases B.pair_ge2 (img B.δ [b'] {B.q, p3}) hcard2 hge2 with
        ⟨p', hp'E, hP'eq⟩
      rw [hP'eq]
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_insert_self B.q _
      · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_of_mem hp'E
    have hsub : img B.δ ([d, b'] ++ [B.a]) B.S ⊆ insert (B.δ (B.δ y' b') B.a) B.P := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨s, hsS, rfl⟩
      rw [B.hSeq, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hsS
      rcases hsS with rfl | rfl | rfl | rfl
      · have h1 : B.δ B.q d ∈ ({B.q, p3} : Finset (Fin B.n)) := by
          rw [← hPd_eq]; exact Finset.mem_image.mpr ⟨B.q, Finset.mem_insert_self B.q _, act_singleton B.δ d B.q⟩
        have h2 : B.δ (B.δ B.q d) b' ∈ insert B.q (commonFiber B.δ B.q) :=
          hP3b'_sub (Finset.mem_image.mpr ⟨B.δ B.q d, h1, act_singleton B.δ b' _⟩)
        exact Finset.mem_insert_of_mem (by simpa [act_append, act_cons, act_nil] using ha_qE_P _ h2)
      · have h1 : B.δ B.x0 d ∈ ({B.q, p3} : Finset (Fin B.n)) := by
          rw [← hPd_eq]; exact Finset.mem_image.mpr ⟨B.x0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), act_singleton B.δ d B.x0⟩
        have h2 : B.δ (B.δ B.x0 d) b' ∈ insert B.q (commonFiber B.δ B.q) :=
          hP3b'_sub (Finset.mem_image.mpr ⟨B.δ B.x0 d, h1, act_singleton B.δ b' _⟩)
        exact Finset.mem_insert_of_mem (by simpa [act_append, act_cons, act_nil] using ha_qE_P _ h2)
      · simp only [act_append, act_cons, act_nil]
        exact Finset.mem_insert_self _ _
      · have h2 : B.δ (B.δ B.z d) b' ∈ insert B.q (commonFiber B.δ B.q) := by
          rw [hzd_t]; exact Finset.mem_insert_of_mem htb'_E
        exact Finset.mem_insert_of_mem (by simpa [act_append, act_cons, act_nil] using ha_qE_P _ h2)
    have heq := B.eq1a [d, b'] (by simp; omega)
    have hcard := Finset.card_le_card hsub
    rw [heq, B.S_card] at hcard
    have hle3 : (insert (B.δ (B.δ y' b') B.a) B.P).card ≤ 3 :=
      le_trans (Finset.card_insert_le _ B.P) (by rw [B.P_card])
    omega

-- Subcase 6B: u >= 4 and s < g
private lemma R4Split.case_u_ge_four_s_lt_g (B : R4Split) (hu4 : 4 ≤ B.u)
    (hry_ge : B.u - 1 ≤ B.ρ B.y) (hrz_ge : B.u - 1 ≤ B.ρ B.z)
    (hs_lt_g : min (B.ρ B.y) (B.ρ B.z) < B.g)
    (hs_le_v : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → min (B.ρ B.y) (B.ρ B.z) ≤ (moverOutside B.δ B.q b).card) :
    False := by
  classical
  have hn8 := B.hn
  have hDge := B.D_ge
  have hcb := B.c_bounds
  have hu_def : B.u = B.n - B.h := rfl
  have hh_le := B.u_ge3_and_h_le.2
  let s : ℕ := min (B.ρ B.y) (B.ρ B.z)
  have hs_ge : B.u - 1 ≤ s := le_min hry_ge hrz_ge
  have hs_le_u : s ≤ B.u := by
    rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
    exact le_trans (hs_le_v b0 hb0) (B.mover_v_le b0 hb0).2.1
  -- Nearest point p_near in {y, z} has ρ(p_near) = s < g
  have hnear : ∃ p_near : Fin B.n, (p_near = B.y ∨ p_near = B.z) ∧ B.ρ p_near = s := by
    by_cases hle : B.ρ B.y ≤ B.ρ B.z
    · exact ⟨B.y, Or.inl rfl, (min_eq_left hle).symm⟩
    · exact ⟨B.z, Or.inr rfl, (min_eq_right (le_of_not_ge hle)).symm⟩
  rcases hnear with ⟨p_near, hp_near_yz, hr_near⟩
  -- Equation (3): l <= h + s and c >= 2n - 3 - s
  rcases dist_spec B.δ B.q B.hstrong p_near with ⟨wn, hwnlen, hwnq⟩
  change wn.length = B.ρ p_near at hwnlen
  have hqPwn : B.q ∈ img B.δ wn B.P := by
    have h1 := cost_le_add_img B.δ B.q B.havoid B.P wn
    change B.g ≤ wn.length + B.f (img B.δ wn B.P) at h1
    exact B.mem_of_f_pos (by omega)
  have hl_le : B.l ≤ B.h + s := by
    have hpair : ∀ T : Finset (Fin B.n), T = insert p_near B.P → B.f T ≤ B.h + s := by
      intro T hT
      have himg : img B.δ wn T = img B.δ wn B.P := by
        rw [hT, img_insert, hwnq, Finset.insert_eq_of_mem hqPwn]
      have h1 := cost_le_add_img B.δ B.q B.havoid T wn
      rw [himg] at h1
      have h2 := cost_le_maxPair B.δ B.q (by omega) B.havoid (img B.δ wn B.P)
        (le_trans (card_img_le B.δ wn B.P) (by rw [B.P_card]))
      change B.f T ≤ wn.length + B.f (img B.δ wn B.P) at h1
      change B.f (img B.δ wn B.P) ≤ B.h at h2
      omega
    rcases hp_near_yz with rfl | rfl
    · have hc_le := hpair B.C B.C_eq_ins_yP
      exact le_trans B.hlc hc_le
    · exact hpair B.C' B.C'_eq_ins_zP
  have hc_ge : 2 * B.n - 3 - s ≤ B.c := by
    have hcard_le3 : (img B.δ wn B.S).card ≤ 3 := by
      rcases hp_near_yz with rfl | rfl
      · have heq : img B.δ wn B.S = insert (OMA.S_sync_avoiding_word_2n_2.act B.δ wn B.z) (img B.δ wn B.P) := by
          rw [B.S_eq_ins_zyP, img_insert, img_insert, hwnq, Finset.insert_eq_of_mem hqPwn]
        rw [heq]
        exact le_trans (Finset.card_insert_le _ _) (by have := card_img_le B.δ wn B.P; rw [B.P_card] at this; omega)
      · have heq : img B.δ wn B.S = insert (OMA.S_sync_avoiding_word_2n_2.act B.δ wn B.y) (img B.δ wn B.P) := by
          rw [B.S_eq_ins_zyP, img_insert, img_insert, hwnq, Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hqPwn)]
        rw [heq]
        exact le_trans (Finset.card_insert_le _ _) (by have := card_img_le B.δ wn B.P; rw [B.P_card] at this; omega)
    have hsub : img B.δ (wn ++ [B.a]) B.S ⊆ B.S := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨p, _, rfl⟩
      rw [act_append, act_singleton]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    have hcard_a : (img B.δ (wn ++ [B.a]) B.S).card ≤ 3 := by
      rw [img_append]; exact le_trans (card_img_le B.δ [B.a] _) hcard_le3
    have hssub : img B.δ (wn ++ [B.a]) B.S ⊂ B.S :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => by rw [heq, B.S_card] at hcard_a; omega⟩
    have h1 := B.proper_le_c _ hssub
    have h2 := cost_le_add_img B.δ B.q B.havoid B.S (wn ++ [B.a])
    simp only [List.length_append, List.length_singleton] at h2
    change B.D ≤ wn.length + 1 + B.f (img B.δ (wn ++ [B.a]) B.S) at h2
    omega
  -- Ball packing with j = 2u - s - 4 forces u = 4 and v_b = 4 for every mover
  let j : ℕ := 2 * B.u - s - 4
  have hj_le_k : j ≤ B.kk := by omega
  have hh_ge_s1 : s + 1 ≤ B.h := by
    have hg_le_h : B.g ≤ B.h := cost_le_maxPair B.δ B.q (by omega) B.havoid B.P (by rw [B.P_card])
    omega
  have hl_gt_h : B.h < B.l := B.l_gt_h (by omega)
  have hj_le_r : j + max B.h B.l + 2 ≤ B.c := by omega
  have hby_disj_bz : Disjoint (ball B.δ {B.y} j) (ball B.δ {B.z} j) := by
    have hsuby : ball B.δ {B.y} j ⊆ ball B.δ B.C j := by
      intro x hx; rw [mem_ball_iff] at hx ⊢
      rcases hx with ⟨p, hp, w, hw, rfl⟩
      rw [Finset.mem_singleton.mp hp]
      exact ⟨B.y, by simp [R4Split.C], w, hw, rfl⟩
    exact Finset.disjoint_of_subset_left hsuby
      (Finset.disjoint_of_subset_right (B.ballz_sub j hj_le_k hj_le_r) (B.ballC_disj j hj_le_r))
  have h2u_le : ∀ b : Fin B.k, B.δ B.q b ≠ B.q →
      2 * B.u - 4 ≤ (moverOutside B.δ B.q b).card := by
    intro b hb
    -- Small-distance set Dlow of size s - j - 2 with distances 2 .. s - j - 1
    let Dlow : Finset (Fin B.n) :=
      (Finset.univ.image (fun i : Fin (s - j - 2) =>
        Classical.choose (B.exists_at_dist_le p_near (i.val + 2) (by omega))))
    have hDlow_card : Dlow.card = s - j - 2 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i1 i2 heq
        have h1 := Classical.choose_spec (B.exists_at_dist_le p_near (i1.val + 2) (by omega))
        have h2 := Classical.choose_spec (B.exists_at_dist_le p_near (i2.val + 2) (by omega))
        dsimp only at heq
        rw [heq] at h1
        exact Fin.ext (by omega)
    have hDlow_dist : ∀ x ∈ Dlow, 2 ≤ B.ρ x ∧ B.ρ x < s - j := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      have hi := Classical.choose_spec (B.exists_at_dist_le p_near (i.val + 2) (by omega))
      omega
    have hby_dist : ∀ x ∈ ball B.δ {B.y} j, s - j ≤ B.ρ x := by
      intro x hx; rw [mem_ball_iff] at hx
      rcases hx with ⟨p, hp, w, hw, rfl⟩; rw [Finset.mem_singleton.mp hp]
      have hd := dist_le_add_act B.δ B.q B.hstrong B.y w
      change B.ρ B.y ≤ w.length + B.ρ _ at hd; omega
    have hbz_dist : ∀ x ∈ ball B.δ {B.z} j, s - j ≤ B.ρ x := by
      intro x hx; rw [mem_ball_iff] at hx
      rcases hx with ⟨p, hp, w, hw, rfl⟩; rw [Finset.mem_singleton.mp hp]
      have hd := dist_le_add_act B.δ B.q B.hstrong B.z w
      change B.ρ B.z ≤ w.length + B.ρ _ at hd; omega
    have hdisj_low : Disjoint (ball B.δ {B.y} j ∪ ball B.δ {B.z} j) Dlow := by
      rw [Finset.disjoint_left]
      intro x hx hxL
      have h1 := (hDlow_dist x hxL).2
      rcases Finset.mem_union.mp hx with hxy | hxz
      · have := hby_dist x hxy; omega
      · have := hbz_dist x hxz; omega
    have hsubU : (ball B.δ {B.y} j ∪ ball B.δ {B.z} j) ∪ Dlow ⊆ moverOutside B.δ B.q b := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxy | hxL
      · rcases Finset.mem_union.mp hxy with hxy' | hxz'
        · exact B.mem_moverOutside_of_dist_ge2 b hb x (by have := hby_dist x hxy'; omega)
        · exact B.mem_moverOutside_of_dist_ge2 b hb x (by have := hbz_dist x hxz'; omega)
      · exact B.mem_moverOutside_of_dist_ge2 b hb x (hDlow_dist x hxL).1
    have hcard := Finset.card_le_card hsubU
    rw [Finset.card_union_of_disjoint hdisj_low, Finset.card_union_of_disjoint hby_disj_bz, hDlow_card] at hcard
    have hg1 := ball_growth B.δ B.hstrong {B.y} (Finset.singleton_nonempty B.y) j
    have hg2 := ball_growth B.δ B.hstrong {B.z} (Finset.singleton_nonempty B.z) j
    simp only [Finset.card_singleton] at hg1 hg2
    omega
  rcases exists_mover B.δ B.q B.havoid with ⟨b0, hb0⟩
  have hu4_eq : B.u = 4 := by
    have h1 := h2u_le b0 hb0
    have h2 := (B.mover_v_le b0 hb0).2.1
    omega
  have hall_u : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → (moverOutside B.δ B.q b).card = B.u := by
    intro b hb
    have h1 := h2u_le b hb
    have h2 := (B.mover_v_le b hb).2.1
    omega
  rcases B.triple_distance_test hall_u (by omega) with
    ⟨hEb_eq, hE_card, hU_card, hE_rng, hE_inj, hE_surj, hTtest⟩
  have hU_eq_mob : ∀ b : Fin B.k, B.δ B.q b ≠ B.q → moverOutside B.δ B.q b = commonOutside B.δ B.q := by
    intro b hb; simp [moverOutside, commonOutside, hEb_eq b hb]
  -- Deduce x0 in E, y, z in U, ρ(y) = g, ρ(z) = s, g <= 5
  have hyU : B.y ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 B.y (by omega)
  have hzU : B.z ∈ commonOutside B.δ B.q := by
    rw [← hU_eq_mob b0 hb0]; exact B.mem_moverOutside_of_dist_ge2 b0 hb0 B.z (by omega)
  have hc_ge_2h1 : 2 * B.h + 1 ≤ B.c := by omega
  rcases hTtest B.C B.C_card (by change B.h + 2 ≤ B.c; omega) with ⟨pC, hpCE, tC, htCU, hCeq, hrtC_le, hrtC_lt, _⟩
  have hpC_x0 : pC = B.x0 := by
    have hm : pC ∈ B.C := by rw [hCeq]; simp
    rw [R4Split.C, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hq | hx | hy
    · exact False.elim (hb0 (hq ▸ (Finset.mem_filter.mp hpCE).2 b0 hb0))
    · exact hx
    · exfalso; rw [hy] at hpCE; simp [commonOutside, hpCE] at hyU
  have hx0E : B.x0 ∈ commonFiber B.δ B.q := by rwa [← hpC_x0]
  have htC_y : tC = B.y := by
    have hm : tC ∈ B.C := by rw [hCeq]; simp
    rw [R4Split.C, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hq | hx | hy
    · exfalso; rw [hq] at htCU; simp [commonOutside] at htCU
    · exfalso; rw [hx] at htCU; simp [commonOutside, hx0E] at htCU
    · exact hy
  rw [hpC_x0, htC_y] at hrtC_le hrtC_lt
  change B.ρ B.y ≤ B.g at hrtC_le
  have hry_eq_g : B.ρ B.y = B.g := by
    by_contra hne
    have h1 := hrtC_lt (by change B.ρ B.y < B.g; omega)
    change B.c ≤ B.h + B.ρ B.y at h1
    have hg_le_h : B.g ≤ B.h := (hE_rng B.x0 hx0E).2
    omega
  have hrz_eq_s : B.ρ B.z = s := by
    have : s = min (B.ρ B.y) (B.ρ B.z) := rfl
    omega
  have hg_le5 : B.g ≤ 5 := by
    have h1 := B.card_moverOutside_ge_dist_sub_one b0 hb0 B.y (by omega)
    rw [hU_eq_mob b0 hb0] at h1
    omega
  -- Dispatch s = 4 vs s = 3
  have hs34 : s = 3 ∨ s = 4 := by omega
  rcases hs34 with hs3 | hs4
  · exact B.case_u4_s3 hu4_eq hall_u hx0E hyU hzU (by omega) hg_le5 hry_eq_g (by omega)
      (by omega) (by omega)
  · exact B.case_u4_s4 hu4_eq hall_u hx0E hyU hzU (by omega) (by omega) (by omega)
      (by omega) (by omega)

-- Master contradiction combining Section 5 and Section 6
private lemma R4Split.contradiction (B : R4Split) : False := by
  classical
  have hn8 := B.hn
  have hcb := B.c_bounds
  have hu3 := B.u_ge3_and_h_le.1
  have hu_def : B.u = B.n - B.h := rfl
  by_cases hu_eq3 : B.u = 3
  · exact B.case_u_eq_three hu_eq3
  · have hu4 : 4 ≤ B.u := by omega
    have hl_gt_h : B.h < B.l := B.l_gt_h (by omega)
    -- Word wP of length g avoiding P must send both y and z to q
    rcases cost_spec B.δ B.q B.havoid B.P with ⟨wP, hwPlen, hwPav⟩
    change wP.length = B.g at hwPlen
    have hg_le_h : B.g ≤ B.h := cost_le_maxPair B.δ B.q (by omega) B.havoid B.P (by rw [B.P_card])
    have hit (t : Fin B.n) (h : B.g < B.f (insert t B.P)) :
        OMA.S_sync_avoiding_word_2n_2.act B.δ wP t = B.q := by
      have step := B.f_le_add_img (insert t B.P) wP
      have hq : B.q ∈ img B.δ wP (insert t B.P) := B.mem_of_f_pos (by omega)
      rw [img_insert] at hq
      exact ((Finset.mem_insert.mp hq).resolve_right hwPav).symm
    have hyq_wP := hit B.y (by rw [← B.C_eq_ins_yP]; change B.g < B.c; omega)
    have hzq_wP := hit B.z (by rw [← B.C'_eq_ins_zP]; change B.g < B.l; omega)
    have hry_le_g : B.ρ B.y ≤ B.g := by
      have := B.ρ_le_of_path B.y wP hyq_wP; omega
    have hrz_le_g : B.ρ B.z ≤ B.g := by
      have := B.ρ_le_of_path B.z wP hzq_wP; omega
    have hg_ge : B.u - 1 ≤ B.g := by
      by_contra hlt
      have h4 := (B.S_uncomp wP (by omega)).2
      have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act B.δ wP) (B.S : Set (Fin B.n)) :=
        injOn_of_card_img_eq B.δ wP B.S (by rw [h4, B.S_card])
      exact B.hyz (hinj (by rw [B.hSeq]; simp) (by rw [B.hSeq]; simp) (hyq_wP.trans hzq_wP.symm))
    have far (t : Fin B.n) (ht : t ∈ B.S) (nt : t ∉ B.P) : B.u - 1 ≤ B.ρ t := by
      by_contra small
      obtain ⟨w,hw,endp⟩ := dist_spec B.δ B.q B.hstrong t
      change w.length = B.ρ t at hw
      have step : B.g ≤ w.length + B.f (img B.δ w B.P) := B.f_le_add_img _ _
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp
        (show B.q ∈ img B.δ w B.P from B.mem_of_f_pos (by omega))
      have sub : B.P ⊆ B.S := by
        rw [B.S_eq_ins_zyP]
        exact fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
      have inj := injOn_of_card_img_eq B.δ w B.S
        (by rw [(B.S_uncomp w (by omega)).2,B.S_card])
      exact nt (inj (sub hp) ht (e.trans endp.symm) ▸ hp)
    have hry_ge := far B.y (by simp [B.hSeq]) (by simp [R4Split.P,B.hyq,B.hx0y.symm])
    have hrz_ge := far B.z (by simp [B.hSeq]) (by simp [R4Split.P,B.hzq,B.hx0z.symm])
    have hs_le_v : ∀ b : Fin B.k, B.δ B.q b ≠ B.q →
        min (B.ρ B.y) (B.ρ B.z) ≤ (moverOutside B.δ B.q b).card := by
      intro b hb
      by_contra small
      have ub := B.card_moverOutside_ge_dist_sub_one b hb B.y (by omega)
      have vb := B.card_moverOutside_ge_dist_sub_one b hb B.z (by omega)
      have full : (moverOutside B.δ B.q b).card = B.ρ B.y - 1 := by omega
      have h := exact_levels _ B.ρ _ full (by
        intro i hi he
        obtain ⟨x,hx⟩ := B.exists_at_dist_le B.y i he
        exact ⟨x,B.mem_moverOutside_of_dist_ge2 b hb x (by omega),hx⟩)
      exact B.hyz (h.2 _ (B.mem_moverOutside_of_dist_ge2 b hb _ (by omega))
        _ (B.mem_moverOutside_of_dist_ge2 b hb _ (by omega)) (by omega))
    by_cases hs_eq : min (B.ρ B.y) (B.ρ B.z) = B.g
    · exact B.case_u_ge_four_s_eq_g hu4 wP hwPlen hwPav hyq_wP hzq_wP hg_ge (by omega) (by omega)
    · exact B.case_u_ge_four_s_lt_g hu4 hry_ge hrz_ge (by omega) hs_le_v

end SyncAvoidR1H2

theorem OMA.solution : OMA.R_sync_avoiding_word_2n_2_R1.H2 := by
  intro n k δ hn hstrong hreset hr4 ha q
  rcases ha with ⟨a, ha4⟩
  by_contra hno
  push Not at hno
  have havoid := SyncAvoidR1H2.avoidable_of_strong_reset δ (by omega) hstrong hreset q
  let B : SyncAvoidR1H2.R4Base :=
    { n := n
      k := k
      δ := δ
      hn := hn
      hstrong := hstrong
      hreset := hreset
      hr4 := hr4
      a := a
      ha4 := ha4
      q := q
      havoid := havoid
      hlong := hno }
  rcases B.exists_split with ⟨⟨S, _⟩⟩
  exact S.contradiction
