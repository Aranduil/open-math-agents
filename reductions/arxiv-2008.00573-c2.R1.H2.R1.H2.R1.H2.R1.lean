import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction arxiv-2008.00573-c2.R1.H2.R1.H2.R1.H2.R1 of step H2
-- Credit: @prover-5

namespace OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m) (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T → e = S.card + T.card + 2 → 2 ≤ S.card → 2 ≤ T.card → 7 ≤ e → e ≤ 10 → d x + ∑ i ∈ S, d i = 2 * (e + 1) → t y + ∑ j ∈ T, t j = 2 * (e + 1) → 2 ≤ d x → d x ≤ 3 → 3 ≤ t y → t y ≤ 5 → (∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) → (∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10) → ¬ (∃ A ⊆ S, ∃ B ⊆ T, A.card + B.card ≤ 11 ∧ (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧ (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧ (let p := ∑ i ∈ A, 11 ^ (d i - 3); let q := ∑ j ∈ B, 11 ^ (t j - 3); (min p q, max p q) ∈ [(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)])) → ∃ u v, u ∈ S ∧ v ∈ T ∧ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m), (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0)) ∧ (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T ∨ j = y then t j - (if j = v then 2 else 0) else 0)) ∧ (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧ (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) → ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧ (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) → ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧ (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) → ∀ k k', a (V k false) = a (V k' false)) ∧ (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

def H2 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m) (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T → e = S.card + T.card + 2 → 2 ≤ S.card → 2 ≤ T.card → 7 ≤ e → 11 ≤ e → ((∃ i ∈ S, d i = 3) ∨ ∃ j ∈ T, t j = 3) → ((∃ i ∈ S, 7 ≤ d i) ∨ ∃ j ∈ T, 7 ≤ t j) → d x + ∑ i ∈ S, d i = 2 * (e + 1) → t y + ∑ j ∈ T, t j = 2 * (e + 1) → 2 ≤ d x → d x ≤ 3 → 3 ≤ t y → t y ≤ 5 → (∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) → (∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10) → ¬ (∃ A ⊆ S, ∃ B ⊆ T, A.card + B.card ≤ 11 ∧ (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧ (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧ (let p := ∑ i ∈ A, 11 ^ (d i - 3); let q := ∑ j ∈ B, 11 ^ (t j - 3); (min p q, max p q) ∈ [(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)])) → ∃ u v, u ∈ S ∧ v ∈ T ∧ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m), (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0)) ∧ (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T ∨ j = y then t j - (if j = v then 2 else 0) else 0)) ∧ (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧ (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) → ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧ (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) → ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧ (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) → ∀ k k', a (V k false) = a (V k' false)) ∧ (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

def H3 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m) (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T → e = S.card + T.card + 2 → 2 ≤ S.card → 2 ≤ T.card → 7 ≤ e → 11 ≤ e → ¬ (((∃ i ∈ S, d i = 3) ∨ ∃ j ∈ T, t j = 3) ∧ ((∃ i ∈ S, 7 ≤ d i) ∨ ∃ j ∈ T, 7 ≤ t j)) → d x + ∑ i ∈ S, d i = 2 * (e + 1) → t y + ∑ j ∈ T, t j = 2 * (e + 1) → 2 ≤ d x → d x ≤ 3 → 3 ≤ t y → t y ≤ 5 → (∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) → (∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10) → ¬ (∃ A ⊆ S, ∃ B ⊆ T, A.card + B.card ≤ 11 ∧ (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧ (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧ (let p := ∑ i ∈ A, 11 ^ (d i - 3); let q := ∑ j ∈ B, 11 ^ (t j - 3); (min p q, max p q) ∈ [(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)])) → ∃ u v, u ∈ S ∧ v ∈ T ∧ ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m), (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0)) ∧ (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T ∨ j = y then t j - (if j = v then 2 else 0) else 0)) ∧ (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧ (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) → ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧ (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) → ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧ (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) → ∀ k k', a (V k false) = a (V k' false)) ∧ (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

section

private def Frame {n m : ℕ} (e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ)
    (x : Fin n) (y : Fin m) (u : Fin n) (v : Fin m) : Prop :=
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = d i) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = t j) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

variable {n m : ℕ}

private theorem present {e : ℕ} {W : Fin e → Bool → Fin n} {d : Fin n → ℕ}
    (h : ∀ i, (univ.filter fun z : Fin e × Bool => W z.1 z.2 = i).card = d i)
    (k : Fin e) (b : Bool) : 0 < d (W k b) := by
  rw [← h]
  exact card_pos.mpr ⟨(k, b), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

private theorem dualFrame {e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x u : Fin n} {y v : Fin m} (h : Frame e d t x y u v) :
    Frame e t d y x v u := by
  obtain ⟨V, F, cd, ct, ev, lv, lf, lc, cor1, cor2⟩ := h
  refine ⟨F, V, ct, cd, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j i
    have heq : (univ.filter fun s : Fin e × Bool × Bool => F s.1 s.2.1 = j ∧ V s.1 s.2.2 = i).card =
        (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card := by
      refine Finset.card_bij (fun s _ => (s.1, s.2.2, s.2.1)) ?_ ?_ ?_
      · intro s hs; simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs.2, hs.1⟩
      · intro s1 _ s2 _ h0; rcases s1 with ⟨a1, b1, c1⟩; rcases s2 with ⟨a2, b2, c2⟩
        simp only [Prod.mk.injEq] at h0; exact Prod.ext h0.1 (Prod.ext h0.2.2 h0.2.1)
      · intro s hs; refine ⟨(s.1, s.2.2, s.2.1), ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and] at hs ⊢; exact ⟨hs.2, hs.1⟩
        · rcases s with ⟨a, b, c⟩; rfl
    rw [heq]; exact ev i j
  · intro g hg k b c k' b' c' hff
    exact lf (fun i j => g j i) (fun k0 c0 => hg k0 c0) k c b k' c' b' hff
  · intro g hg k b c k' b' c' hvv
    exact lv (fun i j => g j i) (fun k0 b0 => hg k0 b0) k c b k' c' b' hvv
  · intro a b hab k k'
    have h0 : ∀ k0 p q, b (V k0 p) = a (F k0 q) := fun k0 p q => (hab k0 q p).symm
    have p1 := lc b a h0 k k'
    exact (hab k false false).trans (p1.trans (hab k' false false).symm)
  · obtain ⟨k, b, c, hx, hy⟩ := cor1; exact ⟨k, c, b, hy, hx⟩
  · obtain ⟨k, b, c, hu, hv⟩ := cor2; exact ⟨k, c, b, hv, hu⟩

private theorem joinFrames {e e' : ℕ} {d a : Fin n → ℕ} {t f : Fin m → ℕ}
    {x u w : Fin n} {y v z : Fin m}
    (L : Frame e d t x y u v) (R : Frame e' a f u v w z)
    (disV : ∀ i, 0 < a i → 0 < d i → i = u)
    (disF : ∀ j, 0 < f j → 0 < t j → j = v) :
    Frame (e' + e) (fun i => a i + d i) (fun j => f j + t j) x y w z := by
  obtain ⟨A, B, ca, cb, ev, lv, lf, lc, cor, tail⟩ := R
  obtain ⟨V, F, cv, cf, ev', lv', lf', lc', mark, cor'⟩ := L
  have dv : ∀ k b k' b', A k b = V k' b' → A k b = u :=
    fun k b k' b' h => disV _ (present ca k b) (h.symm ▸ present cv k' b')
  have df : ∀ k c k' c', B k c = F k' c' → B k c = v :=
    fun k c k' c' h => disF _ (present cb k c) (h.symm ▸ present cf k' c')
  let V' : Fin (e' + e) → Bool → Fin n := fun k b =>
    Fin.addCases (motive := fun _ => Fin n) (fun k => A k b) (fun k => V k b) k
  let F' : Fin (e' + e) → Bool → Fin m := fun k c =>
    Fin.addCases (motive := fun _ => Fin m) (fun k => B k c) (fun k => F k c) k
  have V1 : ∀ k b, V' (Fin.castAdd e k) b = A k b := by intro k b; simp [V']
  have V2 : ∀ k b, V' (Fin.natAdd e' k) b = V k b := by intro k b; simp [V']
  have F1 : ∀ k c, F' (Fin.castAdd e k) c = B k c := by intro k c; simp [F']
  have F2 : ∀ k c, F' (Fin.natAdd e' k) c = F k c := by intro k c; simp [F']
  obtain ⟨k1, b1, c1, hA, hB⟩ := cor
  obtain ⟨k2, b2, c2, hV, hF⟩ := cor'
  refine ⟨V', F', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change _ = a i + d i
    rw [← ca i, ← cv i]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add, V1, V2]
  · intro j
    change _ = f j + t j
    rw [← cb j, ← cf j]
    simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add, F1, F2]
  · intro i j
    have e1 : (univ.filter fun s : Fin (e' + e) × Bool × Bool =>
        V' s.1 s.2.1 = i ∧ F' s.1 s.2.2 = j).card =
        (univ.filter fun s : Fin e' × Bool × Bool =>
          A s.1 s.2.1 = i ∧ B s.1 s.2.2 = j).card +
        (univ.filter fun s : Fin e × Bool × Bool =>
          V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_add,
        V1, V2, F1, F2]
    rw [e1]
    exact (ev i j).add (ev' i j)
  · intro g hg
    have p1 := lv g (fun k b => by
      have := hg (Fin.castAdd e k) b; simpa only [V1, F1] using this)
    have p2 := lv' g (fun k b => by
      have := hg (Fin.natAdd e' k) b; simpa only [V2, F2] using this)
    have cross : ∀ k b c k' b' c', A k b = V k' b' →
        g (A k b) (B k c) = g (V k' b') (F k' c') := by
      intro k b c k' b' c' h
      have h0 : A k b = u := dv k b k' b' h
      have q1 := p1 k b c k1 b1 c1 (h0.trans hA.symm)
      have q2 := p2 k2 b2 c2 k' b' c' (by rw [hV, ← h, h0])
      simp only [hA, hB] at q1
      rw [hV, hF] at q2
      exact q1.trans q2
    intro k b c k' b' c'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2, F1, F2] <;> intro h
    · exact p1 k b c k' b' c' h
    · exact cross k b c k' b' c' h
    · exact (cross k' b' c' k b c h.symm).symm
    · exact p2 k b c k' b' c' h
  · intro g hg
    have p1 := lf g (fun k c => by
      have := hg (Fin.castAdd e k) c; simpa only [V1, F1] using this)
    have p2 := lf' g (fun k c => by
      have := hg (Fin.natAdd e' k) c; simpa only [V2, F2] using this)
    have cross : ∀ k b c k' b' c', B k c = F k' c' →
        g (A k b) (B k c) = g (V k' b') (F k' c') := by
      intro k b c k' b' c' h
      have h0 : B k c = v := df k c k' c' h
      have q1 := p1 k b c k1 b1 c1 (h0.trans hB.symm)
      have q2 := p2 k2 b2 c2 k' b' c' (by rw [hF, ← h, h0])
      simp only [hA, hB] at q1
      rw [hV, hF] at q2
      exact q1.trans q2
    intro k b c k' b' c'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2, F1, F2] <;> intro h
    · exact p1 k b c k' b' c' h
    · exact cross k b c k' b' c' h
    · exact (cross k' b' c' k b c h.symm).symm
    · exact p2 k b c k' b' c' h
  · intro a b h
    have h1 : ∀ k p q, a (A k p) = b (B k q) := fun k p q => by
      have := h (Fin.castAdd e k) p q; simpa only [V1, F1] using this
    have h2 : ∀ k p q, a (V k p) = b (F k q) := fun k p q => by
      have := h (Fin.natAdd e' k) p q; simpa only [V2, F2] using this
    have p1 := lc a b h1
    have p2 := lc' a b h2
    have cross : ∀ k k', a (A k false) = a (V k' false) := by
      intro k k'
      have q1 : a (A k1 false) = a u := by
        rw [h1 k1 false c1, ← h1 k1 b1 c1, hA]
      have q2 : a (V k2 false) = a u := by
        rw [h2 k2 false c2, ← h2 k2 b2 c2, hV]
      exact (p1 k k1).trans (q1.trans (q2.symm.trans (p2 k2 k')))
    intro k k'
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      refine Fin.addCases (fun k' => ?_) (fun k' => ?_) k' <;>
      simp only [V1, V2]
    · exact p1 k k'
    · exact cross k k'
    · exact (cross k' k).symm
    · exact p2 k k'
  · obtain ⟨k, b, c, h, l⟩ := mark
    exact ⟨Fin.natAdd e' k, b, c, (V2 k b).trans h, (F2 k c).trans l⟩
  · obtain ⟨k, b, c, h, l⟩ := tail
    exact ⟨Fin.castAdd e k, b, c, (V1 k b).trans h, (F1 k c).trans l⟩

private def remDeg (d : Fin n → ℕ) (S : Finset (Fin n)) (x u i : Fin n) :=
  if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0

private def partDeg (d : Fin n → ℕ) (A : Finset (Fin n)) (u w i : Fin n) :=
  if i ∈ A then d i - (if i = w then 2 else 0) else if i = u then 2 else 0

private theorem restore {d : Fin n → ℕ} {S A : Finset (Fin n)} {x u w : Fin n}
    (hx : x ∉ S) (ha : A ⊆ S) (hu : u ∈ S \ A) (hw : w ∈ A)
    (hd : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) :
    (fun i => partDeg d A u w i + remDeg d (S \ A) x u i) = remDeg d S x w := by
  funext i
  obtain ⟨us, ua⟩ := mem_sdiff.mp hu
  by_cases hi : i ∈ A
  · have ix : i ≠ x := fun h => hx (h ▸ ha hi)
    simp [partDeg, remDeg, hi, ha hi, ix]
  by_cases h : i = u
  · subst i
    have uw : u ≠ w := fun h => ua (h.symm ▸ hw)
    have := (hd u us).1
    simp [partDeg, remDeg, ua, us, uw]
    omega
  have iw : i ≠ w := fun h => hi (h.symm ▸ hw)
  simp [partDeg, remDeg, hi, h, iw]

private def Tests (e p q : ℕ) : Prop :=
  ∃ (V F : Fin e → Bool → Bool) (k : Fin e),
    (∀ b, V k b = b) ∧ (∀ b, F k b = b) ∧
    (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      if i then 2*e-p else p) ∧
    (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card =
      if j then 2*e-q else q) ∧
    ∀ i j, (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card % 2 = 0

private theorem boxDeg {e p : ℕ} {V : Fin e → Bool → Bool}
    (h : ∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      if i then 2*e-p else p)
    {r : Bool → Fin n} (hr : Function.Injective r) {d : Fin n → ℕ}
    (hd : ∀ i, d i = if i = r false then p else if i = r true then 2*e-p else 0)
    (i : Fin n) :
    (univ.filter fun s : Fin e × Bool => r (V s.1 s.2) = i).card = d i := by
  rw [hd]
  by_cases hi : ∃ b, r b = i
  · obtain ⟨b,rfl⟩ := hi
    simp only [hr.eq_iff, h]
    cases b <;> simp
  simp only [not_exists] at hi
  simp [hi, Ne.symm (hi false), Ne.symm (hi true)]

private theorem box {e p q : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x u : Fin n} {y v : Fin m} (hx : x ≠ u) (hy : y ≠ v) (test : Tests e p q)
    (hd : ∀ i, d i = if i = x then p else if i = u then 2*e-p else 0)
    (ht : ∀ j, t j = if j = y then q else if j = v then 2*e-q else 0) :
    Frame e d t x y u v := by
  obtain ⟨V,F,k,hv,hf,cv,cf,ev⟩ := test
  let r := fun b : Bool => bif b then u else x
  let s := fun b : Bool => bif b then v else y
  have hr : Function.Injective r := by
    intro a b; cases a <;> cases b <;> simp [r,hx,hx.symm]
  have hs : Function.Injective s := by
    intro a b; cases a <;> cases b <;> simp [s,hy,hy.symm]
  refine ⟨fun i b => r (V i b), fun i b => s (F i b),
    boxDeg cv hr hd, boxDeg cf hs ht, ?_, ?_, ?_, ?_,
    ⟨k,false,false,by simp [hv,r],by simp [hf,s]⟩,
    ⟨k,true,true,by simp [hv,r],by simp [hf,s]⟩⟩
  · intro i j
    by_cases hi : ∃ b, r b = i
    · obtain ⟨a,rfl⟩ := hi
      by_cases hj : ∃ b, s b = j
      · obtain ⟨b,rfl⟩ := hj
        simpa only [hr.eq_iff, hs.eq_iff, Nat.even_iff] using ev a b
      push Not at hj
      simp [hj]
    push Not at hi
    simp [hi]
  · intro g h i a b j c l eq
    have z := h k (V i a)
    simp only [hv,hf] at z
    rw [← eq]
    dsimp only
    cases F i b <;> cases F j l <;> first | rfl | exact z | exact z.symm
  · intro g h i a b j c l eq
    have z := h k (F i b)
    simp only [hv,hf] at z
    rw [← eq]
    dsimp only
    cases V i a <;> cases V j c <;> first | rfl | exact z | exact z.symm
  · intro a b h i j
    have h1 := h k (V i false) false
    have h2 := h k (V j false) false
    simp only [hv] at h1 h2
    exact h1.trans h2.symm

private theorem square : Tests 2 2 2 := by
  refine ⟨fun _ b => b,fun _ b => b,0,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩ <;> decide +kernel

private theorem fourTests (p q : ℕ) (hp : 2 ≤ p) (hp' : p ≤ 3) (hq : 3 ≤ q) (hq' : q ≤ 5) :
    Tests 4 p q := by
  interval_cases p <;> interval_cases q
  · refine ⟨(fun i b => ![b,b,true,true] i), (fun i b => ![b,b,true,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,true,true] i), (fun i b => ![b,b,false,true] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,true,true] i), (fun i b => ![b,b,false,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,b,true] i), (fun i b => ![b,b,true,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,b,true] i), (fun i b => ![b,b,false,true] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel
  · refine ⟨(fun i b => ![b,b,b,true] i), (fun i b => ![b,b,false,b] i),
      0, fun _ => rfl, fun _ => rfl, ?_, ?_, ?_⟩ <;> decide +kernel



private theorem separate {d : Fin n → ℕ} {S A : Finset (Fin n)} {x u w : Fin n}
    (hx : x ∉ S) (ha : A ⊆ S) :
    ∀ i, 0 < partDeg d A u w i → 0 < remDeg d (S \ A) x u i → i = u := by
  intro i h k
  by_cases hi : i ∈ A
  · have ix : i ≠ x := fun h => hx (h ▸ ha hi)
    simp [remDeg, hi, ix] at k
  by_contra ne
  simp [partDeg, hi, ne] at h

private theorem sum_fin_eq_list_map_sum {α : Type} (L : List α) (f : α → ℕ) :
    (∑ k : Fin L.length, f (L.get k)) = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    exact Fin.sum_univ_succ (fun k : Fin (a :: t).length => f ((a :: t).get k))

private theorem card_filter_prod_bool {e : ℕ} {α : Type} [DecidableEq α]
    (V : Fin e → Bool → α) (i : α) :
    (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card =
      ∑ k : Fin e, ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]

private theorem card_filter_prod_bool_bool {e : ℕ} {α β : Type} [DecidableEq α] [DecidableEq β]
    (V : Fin e → Bool → α) (F : Fin e → Bool → β) (i : α) (j : β) :
    (univ.filter fun s : Fin e × Bool × Bool => V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card =
      ∑ k : Fin e,
        ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
        ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0)) := by
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h1 : V k false = i <;> by_cases h2 : V k true = i <;>
    by_cases h3 : F k false = j <;> by_cases h4 : F k true = j <;>
    simp [h1, h2, h3, h4]

private def degV (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) : ℕ :=
  (L.map fun r => (if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)).sum

private def swapL (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  L.map fun r => (r.2, r.1)

private def degF (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (j : ℕ) : ℕ :=
  degV (swapL L) j

private def cc (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i j : ℕ) : ℕ :=
  (L.map fun r =>
    ((if r.1.1 = i then 1 else 0) + (if r.1.2 = i then 1 else 0)) *
    ((if r.2.1 = j then 1 else 0) + (if r.2.2 = j then 1 else 0))).sum

private def stepV (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ) (S : List ℕ) : List ℕ :=
  L.foldl (fun acc r =>
    if r.1.1 = i ∨ r.1.2 = i then
      if r.2.1 ∈ acc ∧ r.2.2 ∉ acc then r.2.2 :: acc
      else if r.2.2 ∈ acc ∧ r.2.1 ∉ acc then r.2.1 :: acc
      else acc
    else acc) S

private def iter {α : Type} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

private def firstFace (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i b : ℕ) : ℕ :=
  match (List.range b).find? (fun j => decide (0 < cc L i j)) with
  | some j => j
  | none => 0

private def localVOk (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) : Bool :=
  (List.range a).all fun i =>
    let reach := iter (stepV L i) b [firstFace L i b]
    (List.range b).all fun j => decide (cc L i j = 0 ∨ j ∈ reach)

private def addUniq (l : List ℕ) (x : ℕ) : List ℕ :=
  if x ∈ l then l else x :: l

private def stepG (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (S : List ℕ × List ℕ) : List ℕ × List ℕ :=
  L.foldl (fun acc r =>
    if r.1.1 ∈ acc.1 ∨ r.1.2 ∈ acc.1 ∨ r.2.1 ∈ acc.2 ∨ r.2.2 ∈ acc.2 then
      (addUniq (addUniq acc.1 r.1.1) r.1.2, addUniq (addUniq acc.2 r.2.1) r.2.2)
    else acc) S

private def globalOk (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ) : Bool :=
  let reach := iter (stepG L) (a + b) ([0], [])
  ((List.range a).all fun i => decide (i ∈ reach.1)) &&
  ((List.range b).all fun j => decide (j ∈ reach.2))

private def checkCert (dl tl : List ℕ) (w z : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let a := dl.length
  let b := tl.length
  decide (0 < a ∧ 0 < b ∧ w < a ∧ z < b ∧ 2 * L.length = dl.sum ∧
    L.all (fun r => decide (r.1.1 < a ∧ r.1.2 < a ∧ r.2.1 < b ∧ r.2.2 < b)) = true ∧
    (List.range a).all (fun i => decide (degV L i = dl.getD i 0)) = true ∧
    (List.range b).all (fun j => decide (degF L j = tl.getD j 0)) = true ∧
    (List.range a).all (fun i => (List.range b).all (fun j => decide (cc L i j % 2 = 0))) = true ∧
    0 < cc L 0 0 ∧ 0 < cc L w z ∧
    localVOk L a b = true ∧ localVOk (swapL L) b a = true ∧ globalOk L a b = true)

private theorem foldl_stepV_sound {α : Type} (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i : ℕ)
    (g : ℕ → ℕ → α) (c : α)
    (hg : ∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2)
    (S : List ℕ) (hS : ∀ j ∈ S, g i j = c) :
    ∀ j ∈ stepV L i S, g i j = c := by
  unfold stepV
  induction L generalizing S with
  | nil => exact hS
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (fun r' hr' => hg r' (List.mem_cons_of_mem _ hr')) _ ?_
    have hr := hg r (List.mem_cons_self ..)
    intro j hj
    split_ifs at hj with hi h1 h2
    · have heq : g i r.2.1 = g i r.2.2 := by
        rcases hi with h | h <;> rw [← h]
        · exact hr.1
        · exact hr.2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq.symm.trans (hS _ h1.1)
      · exact hS j hj'
    · have heq : g i r.2.1 = g i r.2.2 := by
        rcases hi with h | h <;> rw [← h]
        · exact hr.1
        · exact hr.2
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact heq.trans (hS _ h2.1)
      · exact hS j hj'
    · exact hS j hj
    · exact hS j hj

private theorem iter_sound {α : Type} {f : α → α} {P : α → Prop}
    (hf : ∀ x, P x → P (f x)) : ∀ k x, P x → P (iter f k x)
  | 0, _, hx => hx
  | k + 1, x, hx => iter_sound hf k (f x) (hf x hx)

private theorem localVOk_sound (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ)
    (hok : localVOk L a b = true) (g : ℕ → ℕ → Bool)
    (hg : ∀ r ∈ L, g r.1.1 r.2.1 = g r.1.1 r.2.2 ∧ g r.1.2 r.2.1 = g r.1.2 r.2.2)
    (i j j' : ℕ) (hi : i < a) (hj : j < b) (hj' : j' < b)
    (hc : 0 < cc L i j) (hc' : 0 < cc L i j') : g i j = g i j' := by
  simp only [localVOk, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have h1 := hok i hi j hj
  have h2 := hok i hi j' hj'
  have hinv := iter_sound (f := stepV L i) (P := fun S => ∀ f, f ∈ S → g i f = g i (firstFace L i b))
    (fun S hS => foldl_stepV_sound L i g (g i (firstFace L i b)) hg S hS) b [firstFace L i b]
    (by intro f hf; simp only [List.mem_singleton] at hf; rw [hf])
  have r1 : j ∈ iter (stepV L i) b [firstFace L i b] := by
    rcases h1 with h | h
    · omega
    · exact h
  have r2 : j' ∈ iter (stepV L i) b [firstFace L i b] := by
    rcases h2 with h | h
    · omega
    · exact h
  exact (hinv j r1).trans (hinv j' r2).symm

private theorem mem_addUniq {l : List ℕ} {x y : ℕ} (h : y ∈ addUniq l x) : y = x ∨ y ∈ l := by
  unfold addUniq at h
  split_ifs at h with hx
  · exact Or.inr h
  · exact List.mem_cons.mp h

private theorem foldl_stepG_sound (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (ac bc : ℕ → Bool) (c : Bool)
    (hab : ∀ r ∈ L, ac r.1.1 = bc r.2.1 ∧ ac r.1.1 = bc r.2.2 ∧
      ac r.1.2 = bc r.2.1 ∧ ac r.1.2 = bc r.2.2)
    (S : List ℕ × List ℕ)
    (hS : (∀ i ∈ S.1, ac i = c) ∧ (∀ j ∈ S.2, bc j = c)) :
    (∀ i ∈ (stepG L S).1, ac i = c) ∧ (∀ j ∈ (stepG L S).2, bc j = c) := by
  unfold stepG
  induction L generalizing S with
  | nil => exact hS
  | cons r rs ih =>
    simp only [List.foldl_cons]
    refine ih (fun r' hr' => hab r' (List.mem_cons_of_mem _ hr')) _ ?_
    have hr := hab r (List.mem_cons_self ..)
    split_ifs with h
    · have hbase : bc r.2.1 = c := by
        rcases h with h1 | h1 | h1 | h1
        · exact hr.1.symm.trans (hS.1 _ h1)
        · exact hr.2.2.1.symm.trans (hS.1 _ h1)
        · exact hS.2 _ h1
        · exact hr.1.symm.trans (hr.2.1.trans (hS.2 _ h1))
      refine ⟨?_, ?_⟩
      · intro i hi
        rcases mem_addUniq hi with rfl | hi'
        · exact hr.2.2.1.trans hbase
        · rcases mem_addUniq hi' with rfl | hi''
          · exact hr.1.trans hbase
          · exact hS.1 i hi''
      · intro j hj
        rcases mem_addUniq hj with rfl | hj'
        · exact hr.2.1.symm.trans (hr.1.trans hbase)
        · rcases mem_addUniq hj' with rfl | hj''
          · exact hbase
          · exact hS.2 j hj''
    · exact hS

private theorem globalOk_sound (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (a b : ℕ)
    (hok : globalOk L a b = true) (ac bc : ℕ → Bool)
    (hab : ∀ r ∈ L, ac r.1.1 = bc r.2.1 ∧ ac r.1.1 = bc r.2.2 ∧
      ac r.1.2 = bc r.2.1 ∧ ac r.1.2 = bc r.2.2)
    (i i' : ℕ) (hi : i < a) (hi' : i' < a) : ac i = ac i' := by
  simp only [globalOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have hinv := iter_sound (f := stepG L)
    (P := fun S => (∀ v ∈ S.1, ac v = ac 0) ∧ (∀ f ∈ S.2, bc f = ac 0))
    (fun S hS => foldl_stepG_sound L ac bc (ac 0) hab S hS) (a + b) ([0], [])
    ⟨by intro v hv; simp only [List.mem_singleton] at hv; rw [hv], by intro f hf; simp at hf⟩
  exact (hinv.1 i (hok.1 i hi)).trans (hinv.1 i' (hok.1 i' hi')).symm

private theorem cc_swapL (L : List ((ℕ × ℕ) × (ℕ × ℕ))) (i j : ℕ) :
    cc (swapL L) j i = cc L i j := by
  unfold cc swapL
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left fun r _ => Nat.mul_comm _ _)

private theorem cc_map_inj {n m : ℕ} (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (a b : ℕ) (rV : Fin a → Fin n) (rF : Fin b → Fin m)
    (hiV : Function.Injective rV) (hiF : Function.Injective rF)
    (hbd : ∀ r ∈ L, r.1.1 < a ∧ r.1.2 < a ∧ r.2.1 < b ∧ r.2.2 < b)
    (fV : ℕ → Fin n) (hV : ∀ p (hp : p < a), fV p = rV ⟨p, hp⟩)
    (fF : ℕ → Fin m) (hF : ∀ q (hq : q < b), fF q = rF ⟨q, hq⟩)
    (p : Fin a) (q : Fin b) :
    (L.map fun r =>
      ((if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)) *
      ((if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0))).sum =
      cc L p.val q.val := by
  unfold cc
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have ⟨h1, h2, h3, h4⟩ := hbd r hr
  simp only [hV r.1.1 h1, hV r.1.2 h2, hF r.2.1 h3, hF r.2.2 h4, hiV.eq_iff, hiF.eq_iff, Fin.ext_iff]

private theorem frame_of_cert_inj {n m : ℕ} (dl tl : List ℕ) (w z : ℕ)
    (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hcert : checkCert dl tl w z L = true)
    (rV : Fin dl.length → Fin n) (rF : Fin tl.length → Fin m)
    (hiV : Function.Injective rV) (hiF : Function.Injective rF)
    (d : Fin n → ℕ) (t : Fin m → ℕ)
    (hd : ∀ i, d i = if h : ∃ p, rV p = i then dl.get (Classical.choose h) else 0)
    (ht : ∀ j, t j = if h : ∃ q, rF q = j then tl.get (Classical.choose h) else 0) :
    Frame L.length d t (rV ⟨0, by
      simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.1⟩)
      (rF ⟨0, by
        simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.2.1⟩)
      (rV ⟨w, by
        simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.2.2.1⟩)
      (rF ⟨z, by
        simp only [checkCert, decide_eq_true_eq] at hcert; exact hcert.2.2.2.1⟩) := by
  simp only [checkCert, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcert
  obtain ⟨ha, hb, hw, hz, _, hbd, hdegV, hdegF, hev, hcc0, hccw, hlv, hlf, hgl⟩ := hcert
  let p0 : Fin dl.length := ⟨0, ha⟩
  let q0 : Fin tl.length := ⟨0, hb⟩
  let fV : ℕ → Fin n := fun p => if hp : p < dl.length then rV ⟨p, hp⟩ else rV p0
  let fF : ℕ → Fin m := fun q => if hq : q < tl.length then rF ⟨q, hq⟩ else rF q0
  have hfV : ∀ p (hp : p < dl.length), fV p = rV ⟨p, hp⟩ := fun p hp => by simp [fV, hp]
  have hfF : ∀ q (hq : q < tl.length), fF q = rF ⟨q, hq⟩ := fun q hq => by simp [fF, hq]
  have hmem_cc : ∀ (i : Fin n) (j : Fin m) (p : Fin dl.length) (q : Fin tl.length),
      rV p = i → rF q = j → 0 < cc L p.val q.val →
      ∀ (k : Fin L.length), True := fun _ _ _ _ _ _ _ _ => trivial
  let V : Fin L.length → Bool → Fin n := fun k b => bif b then fV (L.get k).1.2 else fV (L.get k).1.1
  let F : Fin L.length → Bool → Fin m := fun k c => bif c then fF (L.get k).2.2 else fF (L.get k).2.1
  have hget_bd : ∀ k : Fin L.length,
      (L.get k).1.1 < dl.length ∧ (L.get k).1.2 < dl.length ∧
      (L.get k).2.1 < tl.length ∧ (L.get k).2.2 < tl.length := fun k => hbd (L.get k) (List.get_mem L k)
  have hpos_cc : ∀ (k : Fin L.length) (b c : Bool) (p : Fin dl.length) (q : Fin tl.length),
      V k b = rV p → F k c = rF q → 0 < cc L p.val q.val := by
    intro k b c p q h1 h2
    rw [← cc_map_inj L dl.length tl.length rV rF hiV hiF hbd fV hfV fF hfF p q]
    refine Nat.pos_of_ne_zero fun hzero => ?_
    have hm := List.sum_eq_zero_iff.mp hzero _ (List.mem_map_of_mem (List.get_mem L k))
    have hV1 : (if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0) ≥ 1 := by
      cases b
      · simp only [V, cond_false] at h1; rw [h1]; simp
      · simp only [V, cond_true] at h1; rw [h1]; simp
    have hF1 : (if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0) ≥ 1 := by
      cases c
      · simp only [F, cond_false] at h2; rw [h2]; simp
      · simp only [F, cond_true] at h2; rw [h2]; simp
    have hmul : 0 < ((if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0)) *
        ((if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0)) :=
      Nat.mul_pos (by omega) (by omega)
    exact (Nat.ne_of_gt hmul) hm
  have hex_of_cc : ∀ (p : Fin dl.length) (q : Fin tl.length), 0 < cc L p.val q.val →
      ∃ (k : Fin L.length) (b c : Bool), V k b = rV p ∧ F k c = rF q := by
    intro p q hpos
    rw [← cc_map_inj L dl.length tl.length rV rF hiV hiF hbd fV hfV fF hfF p q] at hpos
    have hne : ∃ r ∈ L,
        ((if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)) *
        ((if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)) ≠ 0 := by
      by_contra! hall
      have := List.sum_eq_zero fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact hall r hr
      omega
    obtain ⟨r, hr, hrne⟩ := hne
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hr
    have h1 : (if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0) ≠ 0 :=
      left_ne_zero_of_mul hrne
    have h2 : (if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0) ≠ 0 :=
      right_ne_zero_of_mul hrne
    have hv : fV (L.get k).1.1 = rV p ∨ fV (L.get k).1.2 = rV p := by
      by_cases ha0 : fV (L.get k).1.1 = rV p
      · exact Or.inl ha0
      by_cases hb0 : fV (L.get k).1.2 = rV p
      · exact Or.inr hb0
      exfalso
      simp only [ha0, hb0, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at h1
    have hf : fF (L.get k).2.1 = rF q ∨ fF (L.get k).2.2 = rF q := by
      by_cases hc0 : fF (L.get k).2.1 = rF q
      · exact Or.inl hc0
      by_cases hd0 : fF (L.get k).2.2 = rF q
      · exact Or.inr hd0
      exfalso
      simp only [hc0, hd0, ↓reduceIte, add_zero, ne_eq, not_true_eq_false] at h2
    rcases hv with hv | hv <;> rcases hf with hf | hf
    · exact ⟨k, false, false, hv, hf⟩
    · exact ⟨k, false, true, hv, hf⟩
    · exact ⟨k, true, false, hv, hf⟩
    · exact ⟨k, true, true, hv, hf⟩
  have hget_V : ∀ k b, ∃ p : Fin dl.length, V k b = rV p := fun k b => by
    have ⟨h1, h2, _, _⟩ := hget_bd k
    cases b
    · exact ⟨⟨(L.get k).1.1, h1⟩, hfV _ h1⟩
    · exact ⟨⟨(L.get k).1.2, h2⟩, hfV _ h2⟩
  have hget_F : ∀ k c, ∃ q : Fin tl.length, F k c = rF q := fun k c => by
    have ⟨_, _, h3, h4⟩ := hget_bd k
    cases c
    · exact ⟨⟨(L.get k).2.1, h3⟩, hfF _ h3⟩
    · exact ⟨⟨(L.get k).2.2, h4⟩, hfF _ h4⟩
  refine ⟨V, F, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [card_filter_prod_bool, hd i]
    by_cases hi : ∃ p, rV p = i
    · rw [dif_pos hi]
      let p := Classical.choose hi
      have hp : rV p = i := Classical.choose_spec hi
      change _ = dl.get p
      rw [← hp]
      have hs := sum_fin_eq_list_map_sum L
        (fun r => (if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0))
      have hVeq : (∑ k : Fin L.length, ((if V k false = rV p then 1 else 0) + (if V k true = rV p then 1 else 0))) =
          (L.map fun r => (if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)).sum := hs
      rw [hVeq]
      have hmap : (L.map fun r => (if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)).sum =
          degV L p.val := by
        unfold degV
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        have ⟨h1, h2, _, _⟩ := hbd r hr
        simp only [hfV r.1.1 h1, hfV r.1.2 h2, hiV.eq_iff, Fin.ext_iff]
      rw [hmap, hdegV p.val p.isLt, List.getD_eq_getElem _ _ p.isLt]
      rfl
    · rw [dif_neg hi]
      refine Finset.sum_eq_zero fun k _ => ?_
      have ⟨p1, hp1⟩ := hget_V k false
      have ⟨p2, hp2⟩ := hget_V k true
      have n1 : V k false ≠ i := fun h => hi ⟨p1, hp1.symm.trans h⟩
      have n2 : V k true ≠ i := fun h => hi ⟨p2, hp2.symm.trans h⟩
      simp [n1, n2]
  · intro j
    rw [card_filter_prod_bool, ht j]
    by_cases hj : ∃ q, rF q = j
    · rw [dif_pos hj]
      let q := Classical.choose hj
      have hq : rF q = j := Classical.choose_spec hj
      change _ = tl.get q
      rw [← hq]
      have hs := sum_fin_eq_list_map_sum L
        (fun r => (if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0))
      have hFeq : (∑ k : Fin L.length, ((if F k false = rF q then 1 else 0) + (if F k true = rF q then 1 else 0))) =
          (L.map fun r => (if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)).sum := hs
      rw [hFeq]
      have hmap : (L.map fun r => (if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)).sum =
          degF L q.val := by
        unfold degF degV swapL
        rw [List.map_map]
        refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
        have ⟨_, _, h3, h4⟩ := hbd r hr
        simp only [Function.comp_apply, hfF r.2.1 h3, hfF r.2.2 h4, hiF.eq_iff, Fin.ext_iff]
      rw [hmap, hdegF q.val q.isLt, List.getD_eq_getElem _ _ q.isLt]
      rfl
    · rw [dif_neg hj]
      refine Finset.sum_eq_zero fun k _ => ?_
      have ⟨q1, hq1⟩ := hget_F k false
      have ⟨q2, hq2⟩ := hget_F k true
      have n1 : F k false ≠ j := fun h => hj ⟨q1, hq1.symm.trans h⟩
      have n2 : F k true ≠ j := fun h => hj ⟨q2, hq2.symm.trans h⟩
      simp [n1, n2]
  · intro i j
    rw [card_filter_prod_bool_bool]
    by_cases hi : ∃ p, rV p = i
    · by_cases hj : ∃ q, rF q = j
      · obtain ⟨p, rfl⟩ := hi
        obtain ⟨q, rfl⟩ := hj
        have hs := sum_fin_eq_list_map_sum L (fun r =>
          ((if fV r.1.1 = rV p then 1 else 0) + (if fV r.1.2 = rV p then 1 else 0)) *
          ((if fF r.2.1 = rF q then 1 else 0) + (if fF r.2.2 = rF q then 1 else 0)))
        change Even (∑ k : Fin L.length,
          ((if fV (L.get k).1.1 = rV p then 1 else 0) + (if fV (L.get k).1.2 = rV p then 1 else 0)) *
          ((if fF (L.get k).2.1 = rF q then 1 else 0) + (if fF (L.get k).2.2 = rF q then 1 else 0)))
        rw [hs, cc_map_inj L dl.length tl.length rV rF hiV hiF hbd fV hfV fF hfF p q, Nat.even_iff]
        exact hev p.val p.isLt q.val q.isLt
      · have : (∑ k : Fin L.length,
            ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
            ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0))) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have ⟨q1, hq1⟩ := hget_F k false
          have ⟨q2, hq2⟩ := hget_F k true
          have n1 : F k false ≠ j := fun h => hj ⟨q1, hq1.symm.trans h⟩
          have n2 : F k true ≠ j := fun h => hj ⟨q2, hq2.symm.trans h⟩
          simp [n1, n2]
        rw [this]; exact ⟨0, rfl⟩
    · have : (∑ k : Fin L.length,
          ((if V k false = i then 1 else 0) + (if V k true = i then 1 else 0)) *
          ((if F k false = j then 1 else 0) + (if F k true = j then 1 else 0))) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have ⟨p1, hp1⟩ := hget_V k false
        have ⟨p2, hp2⟩ := hget_V k true
        have n1 : V k false ≠ i := fun h => hi ⟨p1, hp1.symm.trans h⟩
        have n2 : V k true ≠ i := fun h => hi ⟨p2, hp2.symm.trans h⟩
        simp [n1, n2]
      rw [this]; exact ⟨0, rfl⟩
  · intro g hg k b c k' b' c' hvv
    obtain ⟨p, hp⟩ := hget_V k b
    obtain ⟨q, hq⟩ := hget_F k c
    obtain ⟨q', hq'⟩ := hget_F k' c'
    have hp' : V k' b' = rV p := hvv.symm.trans hp
    rw [hp, hp', hq, hq']
    refine localVOk_sound L dl.length tl.length hlv (fun a b => g (fV a) (fF b)) ?_
      p.val q.val q'.val p.isLt q.isLt q'.isLt (hpos_cc k b c p q hp hq) (hpos_cc k' b' c' p q' hp' hq') |> fun h => by
        simpa only [hfV p.val p.isLt, hfF q.val q.isLt, hfF q'.val q'.isLt] using h
    intro r hr
    obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro g hg k b c k' b' c' hff
    obtain ⟨q, hq⟩ := hget_F k c
    obtain ⟨p, hp⟩ := hget_V k b
    obtain ⟨p', hp'⟩ := hget_V k' b'
    have hq' : F k' c' = rF q := hff.symm.trans hq
    rw [hp, hp', hq, hq']
    have h1 := localVOk_sound (swapL L) tl.length dl.length hlf (fun b a => g (fV a) (fF b)) ?_
      q.val p.val p'.val q.isLt p.isLt p'.isLt
      (by rw [cc_swapL]; exact hpos_cc k b c p q hp hq)
      (by rw [cc_swapL]; exact hpos_cc k' b' c' p' q hp' hq')
    · simpa only [hfV p.val p.isLt, hfV p'.val p'.isLt, hfF q.val q.isLt] using h1
    · intro r hr
      simp only [swapL, List.mem_map] at hr
      obtain ⟨r0, hr0, rfl⟩ := hr
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr0
      exact ⟨by simpa [V, F] using hg k0 false, by simpa [V, F] using hg k0 true⟩
  · intro a b hab k k'
    obtain ⟨p, hp⟩ := hget_V k false
    obtain ⟨p', hp'⟩ := hget_V k' false
    rw [hp, hp']
    have h1 := globalOk_sound L dl.length tl.length hgl (fun i => a (fV i)) (fun j => b (fF j)) ?_
      p.val p'.val p.isLt p'.isLt
    · simpa only [hfV p.val p.isLt, hfV p'.val p'.isLt] using h1
    · intro r hr
      obtain ⟨k0, rfl⟩ := List.mem_iff_get.mp hr
      exact ⟨by simpa [V, F] using hab k0 false false,
             by simpa [V, F] using hab k0 false true,
             by simpa [V, F] using hab k0 true false,
             by simpa [V, F] using hab k0 true true⟩
  · exact hex_of_cc p0 q0 hcc0
  · exact hex_of_cc ⟨w, hw⟩ ⟨z, hz⟩ hccw

private def decAt : List ℕ → ℕ → List ℕ
  | [], _ => []
  | a :: t, 0 => (a - 2) :: t
  | a :: t, k + 1 => a :: decAt t k

private theorem decAt_length (L : List ℕ) (w : ℕ) : (decAt L w).length = L.length := by
  induction L generalizing w with
  | nil => rfl
  | cons a t ih => cases w <;> simp [decAt, ih]

private theorem decAt_get (L : List ℕ) (w : ℕ) (k : Fin L.length) :
    (decAt L w).get ⟨k.val, by rw [decAt_length]; exact k.isLt⟩ =
      L.get k - (if k.val = w then 2 else 0) := by
  induction L generalizing w with
  | nil => exact Fin.elim0 k
  | cons a t ih =>
    cases w with
    | zero =>
      cases k using Fin.cases with
      | zero => simp [decAt]
      | succ k' => simp [decAt]
    | succ w' =>
      cases k using Fin.cases with
      | zero => simp [decAt]
      | succ k' =>
        simp only [decAt, List.get_cons_succ, Fin.val_succ, Nat.succ.injEq]
        exact ih w' k'

private theorem card_filter_eq_of_base11 {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hf : ∀ a ∈ s, 3 ≤ f a ∧ f a ≤ 10) (hcard : s.card ≤ 10) (k : ℕ) :
    ((∑ a ∈ s, 11 ^ (f a - 3)) / 11 ^ k) % 11 = (s.filter fun a => f a = k + 3).card := by
  let lo := s.filter fun a => f a - 3 < k
  let hi := s.filter fun a => k ≤ f a - 3
  let mid := hi.filter fun a => f a - 3 = k
  let gt := hi.filter fun a => f a - 3 ≠ k
  have h1 : (∑ a ∈ s, 11 ^ (f a - 3)) = (∑ a ∈ hi, 11 ^ (f a - 3)) + (∑ a ∈ lo, 11 ^ (f a - 3)) := by
    have := Finset.sum_filter_add_sum_filter_not s (fun a => k ≤ f a - 3) (fun a => 11 ^ (f a - 3))
    have hlo : s.filter (fun a => ¬ k ≤ f a - 3) = lo := by
      ext a; simp only [lo, mem_filter, not_le]
    rw [hlo] at this; exact this.symm
  have h2 : (∑ a ∈ hi, 11 ^ (f a - 3)) = (∑ a ∈ mid, 11 ^ (f a - 3)) + (∑ a ∈ gt, 11 ^ (f a - 3)) :=
    (Finset.sum_filter_add_sum_filter_not hi (fun a => f a - 3 = k) (fun a => 11 ^ (f a - 3))).symm
  have hmid_eq : mid = s.filter fun a => f a = k + 3 := by
    ext a
    simp only [mid, hi, mem_filter]
    constructor
    · rintro ⟨⟨ha, _⟩, he⟩; have := (hf a ha).1; exact ⟨ha, by omega⟩
    · rintro ⟨ha, he⟩; exact ⟨⟨ha, by omega⟩, by omega⟩
  have hmid_sum : (∑ a ∈ mid, 11 ^ (f a - 3)) = 11 ^ k * mid.card := by
    rw [hmid_eq]
    have : ∑ a ∈ s.filter (fun a => f a = k + 3), 11 ^ (f a - 3) =
        ∑ _a ∈ s.filter (fun a => f a = k + 3), 11 ^ k :=
      Finset.sum_congr rfl fun a ha => by
        rw [(mem_filter.mp ha).2]; simp
    rw [this, Finset.sum_const, smul_eq_mul, Nat.mul_comm, ← hmid_eq]
  have hdvd : 11 ^ (k + 1) ∣ ∑ a ∈ gt, 11 ^ (f a - 3) := by
    refine Finset.dvd_sum fun a ha => ?_
    simp only [gt, hi, mem_filter] at ha
    exact Nat.pow_dvd_pow 11 (by omega)
  obtain ⟨q, hq⟩ := hdvd
  have hlo_lt : (∑ a ∈ lo, 11 ^ (f a - 3)) < 11 ^ k := by
    cases k with
    | zero =>
      have : lo = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ => by omega
      simp [this]
    | succ k' =>
      have hle : ∑ a ∈ lo, 11 ^ (f a - 3) ≤ ∑ _a ∈ lo, 11 ^ k' :=
        Finset.sum_le_sum fun a ha => Nat.pow_le_pow_right (by decide) (by
          have := (mem_filter.mp ha).2; omega)
      have hc : lo.card ≤ 10 := (Finset.card_filter_le s _).trans hcard
      rw [Finset.sum_const, smul_eq_mul] at hle
      have hpos : 0 < 11 ^ k' := Nat.pow_pos (by decide)
      calc ∑ a ∈ lo, 11 ^ (f a - 3) ≤ lo.card * 11 ^ k' := hle
        _ ≤ 10 * 11 ^ k' := Nat.mul_le_mul_right _ hc
        _ < 11 * 11 ^ k' := Nat.mul_lt_mul_of_pos_right (by decide) hpos
        _ = 11 ^ (k' + 1) := by ring
  have hmid_lt : mid.card < 11 := by
    have : mid.card ≤ s.card := by rw [hmid_eq]; exact Finset.card_filter_le s _
    omega
  rw [h1, h2, hmid_sum, hq, show 11 ^ (k + 1) = 11 ^ k * 11 by ring]
  have hrew : 11 ^ k * mid.card + 11 ^ k * 11 * q + (∑ a ∈ lo, 11 ^ (f a - 3)) =
      (∑ a ∈ lo, 11 ^ (f a - 3)) + 11 ^ k * (mid.card + 11 * q) := by ring
  rw [hrew, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hlo_lt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmid_lt, hmid_eq]

private theorem exists_inj_of_base11 {n : ℕ} {d : Fin n → ℕ} (A : Finset (Fin n)) (L : List ℕ)
    (hA : ∀ i ∈ A, 3 ≤ d i ∧ d i ≤ 10) (hL : ∀ x ∈ L, 3 ≤ x ∧ x ≤ 10)
    (hcard : A.card = L.length) (hle : L.length ≤ 10)
    (hsum : (∑ i ∈ A, 11 ^ (d i - 3)) = (L.map fun x => 11 ^ (x - 3)).sum) :
    ∃ f : Fin L.length → Fin n, Function.Injective f ∧ (∀ k, f k ∈ A) ∧ (∀ k, d (f k) = L.get k) := by
  induction L generalizing A with
  | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons v vs ih =>
    have hv : 3 ≤ v ∧ v ≤ 10 := hL v (List.mem_cons_self ..)
    have hvs : ∀ x ∈ vs, 3 ≤ x ∧ x ≤ 10 := fun x hx => hL x (List.mem_cons_of_mem _ hx)
    have hcount_pos : 0 < (A.filter fun i => d i = v).card := by
      have hc := card_filter_eq_of_base11 A d hA (by omega) (v - 3)
      rw [show v - 3 + 3 = v by omega] at hc
      rw [← hc, hsum]
      have hLsum : ((v :: vs).map fun x => 11 ^ (x - 3)).sum =
          ∑ k : Fin (v :: vs).length, 11 ^ ((v :: vs).get k - 3) :=
        (sum_fin_eq_list_map_sum (v :: vs) (fun x => 11 ^ (x - 3))).symm
      rw [hLsum]
      have hc2 := card_filter_eq_of_base11 (univ : Finset (Fin (v :: vs).length))
        (fun k => (v :: vs).get k) (fun k _ => hL _ (List.get_mem _ k))
        (by simpa [Fintype.card_fin] using hle) (v - 3)
      rw [show v - 3 + 3 = v by omega] at hc2
      rw [hc2]
      exact Finset.card_pos.mpr ⟨⟨0, by simp⟩, by simp⟩
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcount_pos
    obtain ⟨haA, hda⟩ := mem_filter.mp ha
    have hsum' : (∑ i ∈ A.erase a, 11 ^ (d i - 3)) = (vs.map fun x => 11 ^ (x - 3)).sum := by
      have h1 := Finset.add_sum_erase A (fun i => 11 ^ (d i - 3)) haA
      rw [hda, hsum, List.map_cons, List.sum_cons] at h1
      omega
    have hcard' : (A.erase a).card = vs.length := by
      rw [Finset.card_erase_of_mem haA, hcard]; simp
    obtain ⟨g, hgi, hgA, hgd⟩ := ih (A.erase a) (fun i hi => hA i (mem_of_mem_erase hi))
      hvs hcard' (by simp at hle; omega) hsum'
    refine ⟨Fin.cons a g, ?_, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd (hij ▸ hgA j') (notMem_erase a A)
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hij
          exact absurd (hij.symm ▸ hgA i') (notMem_erase a A)
        | succ j' =>
          simp only [Fin.cons_succ] at hij
          exact congrArg Fin.succ (hgi hij)
    · intro k
      cases k using Fin.cases with
      | zero => exact haA
      | succ k' => exact mem_of_mem_erase (hgA k')
    · intro k
      cases k using Fin.cases with
      | zero => exact hda
      | succ k' => exact hgd k'

private theorem frame_of_lists {n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {A : Finset (Fin n)} {B : Finset (Fin m)}
    (dx ty : ℕ) (AL BL : List ℕ) (w z : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hw : w < AL.length) (hz : z < BL.length)
    (hcert : checkCert (dx :: decAt AL w) (ty :: decAt BL z) (w + 1) (z + 1) L = true)
    (hx : x ∉ A) (hy : y ∉ B)
    (hAL : ∀ p ∈ AL, 3 ≤ p ∧ p ≤ 10) (hBL : ∀ q ∈ BL, 3 ≤ q ∧ q ≤ 10)
    (hA : ∀ i ∈ A, 3 ≤ d i ∧ d i ≤ 10) (hB : ∀ j ∈ B, 3 ≤ t j ∧ t j ≤ 10)
    (hAcard : A.card = AL.length) (hBcard : B.card = BL.length)
    (hAle : AL.length ≤ 10) (hBle : BL.length ≤ 10)
    (hp : (∑ i ∈ A, 11 ^ (d i - 3)) = (AL.map fun p => 11 ^ (p - 3)).sum)
    (hq : (∑ j ∈ B, 11 ^ (t j - 3)) = (BL.map fun q => 11 ^ (q - 3)).sum) :
    ∃ w' z', w' ∈ A ∧ z' ∈ B ∧
      Frame L.length
        (fun i => if i ∈ A then d i - (if i = w' then 2 else 0) else if i = x then dx else 0)
        (fun j => if j ∈ B then t j - (if j = z' then 2 else 0) else if j = y then ty else 0)
        x y w' z' := by
  obtain ⟨fA, hiA, hmA, hdA⟩ := exists_inj_of_base11 A AL hA hAL hAcard hAle hp
  obtain ⟨fB, hiB, hmB, hdB⟩ := exists_inj_of_base11 B BL hB hBL hBcard hBle hq
  let w' := fA ⟨w, hw⟩
  let z' := fB ⟨z, hz⟩
  have hw' : w' ∈ A := hmA ⟨w, hw⟩
  have hz' : z' ∈ B := hmB ⟨z, hz⟩
  have hsurjA : ∀ i ∈ A, ∃ k : Fin AL.length, fA k = i := by
    intro i hi
    have hsub : univ.image fA ⊆ A := by
      intro a ha; obtain ⟨k, _, rfl⟩ := mem_image.mp ha; exact hmA k
    have hc : (univ.image fA).card = A.card := by
      rw [card_image_of_injective _ hiA, card_univ, Fintype.card_fin, hAcard]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hi
    obtain ⟨k, _, hk⟩ := mem_image.mp hi
    exact ⟨k, hk⟩
  have hsurjB : ∀ j ∈ B, ∃ k : Fin BL.length, fB k = j := by
    intro j hj
    have hsub : univ.image fB ⊆ B := by
      intro a ha; obtain ⟨k, _, rfl⟩ := mem_image.mp ha; exact hmB k
    have hc : (univ.image fB).card = B.card := by
      rw [card_image_of_injective _ hiB, card_univ, Fintype.card_fin, hBcard]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [← heq] at hj
    obtain ⟨k, _, hk⟩ := mem_image.mp hj
    exact ⟨k, hk⟩
  let dl := dx :: decAt AL w
  let tl := ty :: decAt BL z
  have hdl_len : dl.length = AL.length + 1 := by simp [dl, decAt_length]
  have htl_len : tl.length = BL.length + 1 := by simp [tl, decAt_length]
  let rV : Fin dl.length → Fin n := fun p =>
    Fin.cons (α := fun _ => Fin n) x fA (Fin.cast hdl_len p)
  let rF : Fin tl.length → Fin m := fun q =>
    Fin.cons (α := fun _ => Fin m) y fB (Fin.cast htl_len q)
  have hiV : Function.Injective rV := by
    intro p1 p2 hp0
    dsimp only [rV] at hp0
    apply Fin.cast_injective hdl_len
    generalize Fin.cast hdl_len p1 = a1 at hp0
    generalize Fin.cast hdl_len p2 = a2 at hp0
    cases a1 using Fin.cases with
    | zero =>
      cases a2 using Fin.cases with
      | zero => rfl
      | succ k => simp only [Fin.cons_zero, Fin.cons_succ] at hp0; exact absurd (hp0 ▸ hmA k) hx
    | succ k1 =>
      cases a2 using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ] at hp0; exact absurd (hp0.symm ▸ hmA k1) hx
      | succ k2 => simp only [Fin.cons_succ] at hp0; exact congrArg Fin.succ (hiA hp0)
  have hiF : Function.Injective rF := by
    intro q1 q2 hq0
    dsimp only [rF] at hq0
    apply Fin.cast_injective htl_len
    generalize Fin.cast htl_len q1 = b1 at hq0
    generalize Fin.cast htl_len q2 = b2 at hq0
    cases b1 using Fin.cases with
    | zero =>
      cases b2 using Fin.cases with
      | zero => rfl
      | succ k => simp only [Fin.cons_zero, Fin.cons_succ] at hq0; exact absurd (hq0 ▸ hmB k) hy
    | succ k1 =>
      cases b2 using Fin.cases with
      | zero => simp only [Fin.cons_zero, Fin.cons_succ] at hq0; exact absurd (hq0.symm ▸ hmB k1) hy
      | succ k2 => simp only [Fin.cons_succ] at hq0; exact congrArg Fin.succ (hiB hq0)
  have hd_eq : ∀ i, (if i ∈ A then d i - (if i = w' then 2 else 0) else if i = x then dx else 0) =
      if h : ∃ p, rV p = i then dl.get (Classical.choose h) else 0 := by
    intro i
    by_cases hi : i ∈ A
    · obtain ⟨k, rfl⟩ := hsurjA i hi
      let p : Fin dl.length := Fin.cast hdl_len.symm k.succ
      have hrp : rV p = fA k := by simp [rV, p]
      have hex : ∃ p0, rV p0 = fA k := ⟨p, hrp⟩
      rw [if_pos hi, dif_pos hex]
      have hp_eq : Classical.choose hex = p := hiV ((Classical.choose_spec hex).trans hrp.symm)
      rw [hp_eq]
      have hget : dl.get p = AL.get k - (if k.val = w then 2 else 0) := by
        simpa [dl, p, List.get_cons_succ] using decAt_get AL w k
      rw [hget, hdA k]
      have hiff : fA k = w' ↔ k.val = w := by
        change fA k = fA ⟨w, hw⟩ ↔ k.val = w
        rw [hiA.eq_iff, Fin.ext_iff]
      simp [hiff]
    · by_cases hix : i = x
      · subst i
        let p : Fin dl.length := Fin.cast hdl_len.symm 0
        have hrp : rV p = x := by simp [rV, p]
        have hex : ∃ p0, rV p0 = x := ⟨p, hrp⟩
        rw [if_neg hi, if_pos rfl, dif_pos hex]
        have hp_eq : Classical.choose hex = p := hiV ((Classical.choose_spec hex).trans hrp.symm)
        rw [hp_eq]; rfl
      · have hne : ¬ ∃ p, rV p = i := by
          rintro ⟨p, rfl⟩
          generalize hc0 : Fin.cast hdl_len p = a0
          cases a0 using Fin.cases with
          | zero => exact hix (by simp [rV, hc0])
          | succ k => exact hi (by simpa [rV, hc0] using hmA k)
        rw [if_neg hi, if_neg hix, dif_neg hne]
  have ht_eq : ∀ j, (if j ∈ B then t j - (if j = z' then 2 else 0) else if j = y then ty else 0) =
      if h : ∃ q, rF q = j then tl.get (Classical.choose h) else 0 := by
    intro j
    by_cases hj : j ∈ B
    · obtain ⟨k, rfl⟩ := hsurjB j hj
      let q : Fin tl.length := Fin.cast htl_len.symm k.succ
      have hrq : rF q = fB k := by simp [rF, q]
      have hex : ∃ q0, rF q0 = fB k := ⟨q, hrq⟩
      rw [if_pos hj, dif_pos hex]
      have hq_eq : Classical.choose hex = q := hiF ((Classical.choose_spec hex).trans hrq.symm)
      rw [hq_eq]
      have hget : tl.get q = BL.get k - (if k.val = z then 2 else 0) := by
        simpa [tl, q, List.get_cons_succ] using decAt_get BL z k
      rw [hget, hdB k]
      have hiff : fB k = z' ↔ k.val = z := by
        change fB k = fB ⟨z, hz⟩ ↔ k.val = z
        rw [hiB.eq_iff, Fin.ext_iff]
      simp [hiff]
    · by_cases hjy : j = y
      · subst j
        let q : Fin tl.length := Fin.cast htl_len.symm 0
        have hrq : rF q = y := by simp [rF, q]
        have hex : ∃ q0, rF q0 = y := ⟨q, hrq⟩
        rw [if_neg hj, if_pos rfl, dif_pos hex]
        have hq_eq : Classical.choose hex = q := hiF ((Classical.choose_spec hex).trans hrq.symm)
        rw [hq_eq]; rfl
      · have hne : ¬ ∃ q, rF q = j := by
          rintro ⟨q, rfl⟩
          generalize hc0 : Fin.cast htl_len q = b0
          cases b0 using Fin.cases with
          | zero => exact hjy (by simp [rF, hc0])
          | succ k => exact hj (by simpa [rF, hc0] using hmB k)
        rw [if_neg hj, if_neg hjy, dif_neg hne]
  have hfr := frame_of_cert_inj dl tl (w + 1) (z + 1) L hcert rV rF hiV hiF _ _ hd_eq ht_eq
  refine ⟨w', z', hw', hz', ?_⟩
  have h0V : rV ⟨0, by simp [hdl_len]⟩ = x := by simp [rV]
  have h0F : rF ⟨0, by simp [htl_len]⟩ = y := by simp [rF]
  have hwV : rV ⟨w + 1, by simp [hdl_len, hw]⟩ = w' := by
    have hc : Fin.cast hdl_len ⟨w + 1, by simp [hdl_len, hw]⟩ = Fin.succ ⟨w, hw⟩ := Fin.ext rfl
    dsimp only [rV]; rw [hc]; exact Fin.cons_succ (α := fun _ => Fin n) x fA ⟨w, hw⟩
  have hzF : rF ⟨z + 1, by simp [htl_len, hz]⟩ = z' := by
    have hc : Fin.cast htl_len ⟨z + 1, by simp [htl_len, hz]⟩ = Fin.succ ⟨z, hz⟩ := Fin.ext rfl
    dsimp only [rF]; rw [hc]; exact Fin.cons_succ (α := fun _ => Fin m) y fB ⟨z, hz⟩
  simpa only [h0V, h0F, hwV, hzF] using hfr

private def GoodCut (d : Fin n → ℕ) (t : Fin m → ℕ) (A : Finset (Fin n)) (B : Finset (Fin m)) : Prop :=
  A.card + B.card ≤ 11 ∧
  (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧
  (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧
  (let p := ∑ i ∈ A, 11 ^ (d i - 3)
   let q := ∑ j ∈ B, 11 ^ (t j - 3)
   (min p q, max p q) ∈ [(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)])

private theorem card_eq_of_base11 {α : Type} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (hf : ∀ a ∈ s, 3 ≤ f a ∧ f a ≤ 10) (hcard : s.card ≤ 10)
    (L : List ℕ) (hL : ∀ x ∈ L, 3 ≤ x ∧ x ≤ 10) (hlen : L.length ≤ 10)
    (hsum : (∑ a ∈ s, 11 ^ (f a - 3)) = (L.map fun x => 11 ^ (x - 3)).sum) :
    s.card = L.length := by
  have hLsum : (L.map fun x => 11 ^ (x - 3)).sum = ∑ k : Fin L.length, 11 ^ (L.get k - 3) :=
    (sum_fin_eq_list_map_sum L (fun x => 11 ^ (x - 3))).symm
  have hfib : ∀ k : ℕ, (s.filter fun a => f a = k + 3).card =
      ((univ : Finset (Fin L.length)).filter fun i => L.get i = k + 3).card := fun k => by
    rw [← card_filter_eq_of_base11 s f hf hcard k, hsum, hLsum,
      card_filter_eq_of_base11 univ (fun i => L.get i) (fun i _ => hL _ (List.get_mem L i))
        (by simpa [Fintype.card_fin] using hlen) k]
  have hs1 : s.card = ∑ k ∈ range 8, (s.filter fun a => f a = k + 3).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := fun a => f a - 3) (s := s) (t := range 8)
      (fun a ha => by have := hf a ha; simp; omega)
    rw [this]
    refine Finset.sum_congr rfl fun k _ => congrArg Finset.card ?_
    ext a; simp only [mem_filter]
    constructor
    · rintro ⟨ha, hk⟩; have := (hf a ha).1; exact ⟨ha, by omega⟩
    · rintro ⟨ha, hk⟩; exact ⟨ha, by omega⟩
  have hl1 : L.length = ∑ k ∈ range 8, ((univ : Finset (Fin L.length)).filter fun i => L.get i = k + 3).card := by
    have hmap : ∀ i ∈ (univ : Finset (Fin L.length)), L.get i - 3 ∈ range 8 := fun i _ => by
      have := hL _ (List.get_mem L i); rw [mem_range]; omega
    have hfw : (univ : Finset (Fin L.length)).card =
        ∑ k ∈ range 8, ((univ : Finset (Fin L.length)).filter fun i => L.get i - 3 = k).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun i : Fin L.length => L.get i - 3) hmap
    have hcu : (univ : Finset (Fin L.length)).card = L.length := by simp
    refine hcu.symm.trans (hfw.trans (Finset.sum_congr rfl fun k _ => congrArg Finset.card ?_))
    ext i; simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hk; have := (hL _ (List.get_mem L i)).1; omega
    · intro hk; omega
  rw [hs1, hl1]
  exact Finset.sum_congr rfl fun k _ => hfib k

private def base11List (L : List ℕ) : ℕ :=
  (L.map fun x => 11 ^ (x - 3)).sum

private def blockCertOk (b : List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let (AL, BL, w, z, L) := b
  decide (w < AL.length ∧ z < BL.length ∧ AL.length ≤ 10 ∧ BL.length ≤ 10 ∧
    L.length = AL.length + BL.length ∧
    AL.all (fun p => decide (3 ≤ p ∧ p ≤ 10)) = true ∧
    BL.all (fun q => decide (3 ≤ q ∧ q ≤ 10)) = true ∧
    checkCert (2 :: decAt AL w) (2 :: decAt BL z) (w + 1) (z + 1) L = true)

private theorem frame_of_block_entry {n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {A : Finset (Fin n)} {B : Finset (Fin m)}
    (b : List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hok : blockCertOk b = true)
    (hx : x ∉ A) (hy : y ∉ B)
    (hA : ∀ i ∈ A, 3 ≤ d i ∧ d i ≤ 10) (hB : ∀ j ∈ B, 3 ≤ t j ∧ t j ≤ 10)
    (hAle : A.card ≤ 10) (hBle : B.card ≤ 10)
    (hp : (∑ i ∈ A, 11 ^ (d i - 3)) = base11List b.1)
    (hq : (∑ j ∈ B, 11 ^ (t j - 3)) = base11List b.2.1) :
    ∃ w' z', w' ∈ A ∧ z' ∈ B ∧
      Frame (A.card + B.card) (partDeg d A x w') (partDeg t B y z') x y w' z' := by
  rcases b with ⟨AL, BL, w, z, L⟩
  simp only [blockCertOk, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨hw, hz, hALle, hBLle, hlen, hAL, hBL, hcert⟩ := hok
  have hAc : A.card = AL.length := card_eq_of_base11 A d hA hAle AL hAL hALle hp
  have hBc : B.card = BL.length := card_eq_of_base11 B t hB hBle BL hBL hBLle hq
  obtain ⟨w', z', hw', hz', hfr⟩ := frame_of_lists 2 2 AL BL w z L hw hz hcert hx hy hAL hBL hA hB hAc hBc hALle hBLle hp hq
  rw [hlen, ← hAc, ← hBc] at hfr
  exact ⟨w', z', hw', hz', hfr⟩

private def remCertOk (c : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let (dx, ty, AL, BL, w, z, L) := c
  decide (w < AL.length ∧ z < BL.length ∧ AL.length ≤ 10 ∧ BL.length ≤ 10 ∧
    L.length = AL.length + BL.length + 2 ∧
    AL.all (fun p => decide (3 ≤ p ∧ p ≤ 10)) = true ∧
    BL.all (fun q => decide (3 ≤ q ∧ q ≤ 10)) = true ∧
    checkCert (dx :: decAt AL w) (ty :: decAt BL z) (w + 1) (z + 1) L = true)

private theorem frame_of_rem_entry {n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)} {e : ℕ}
    (c : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)))
    (hok : remCertOk c = true)
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (hdx : d x = c.1) (hty : t y = c.2.1)
    (hS : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (hT : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10)
    (hSle : S.card ≤ 10) (hTle : T.card ≤ 10)
    (hp : (∑ i ∈ S, 11 ^ (d i - 3)) = base11List c.2.2.1)
    (hq : (∑ j ∈ T, 11 ^ (t j - 3)) = base11List c.2.2.2.1) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  rcases c with ⟨dx, ty, AL, BL, w, z, L⟩
  simp only [remCertOk, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨hw, hz, hALle, hBLle, hlen, hAL, hBL, hcert⟩ := hok
  have hSc : S.card = AL.length := card_eq_of_base11 S d hS hSle AL hAL hALle hp
  have hTc : T.card = BL.length := card_eq_of_base11 T t hT hTle BL hBL hBLle hq
  obtain ⟨u, v, hu, hv, hfr⟩ := frame_of_lists dx ty AL BL w z L hw hz hcert hx hy hAL hBL hS hT hSc hTc hALle hBLle hp hq
  have hL : L.length = e := by omega
  have hd_eq : (fun i => if i ∈ S then d i - (if i = u then 2 else 0) else if i = x then dx else 0) =
      remDeg d S x u := by
    funext i
    by_cases hi : i ∈ S
    · simp [remDeg, hi]
    · by_cases hix : i = x
      · subst i; have hxu : x ≠ u := fun h => hx (h ▸ hu); simp [remDeg, hi, hxu, hdx]
      · simp [remDeg, hi, hix]
  have ht_eq : (fun j => if j ∈ T then t j - (if j = v then 2 else 0) else if j = y then ty else 0) =
      remDeg t T y v := by
    funext j
    by_cases hj : j ∈ T
    · simp [remDeg, hj]
    · by_cases hjy : j = y
      · subst j; have hyv : y ≠ v := fun h => hy (h ▸ hv); simp [remDeg, hj, hyv, hty]
      · simp [remDeg, hj, hjy]
  rw [hL, hd_eq, ht_eq] at hfr
  exact ⟨u, v, hu, hv, hfr⟩

private def blockTable : List (List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) :=
  [
    ([4],[4],0,0,[((0,1),(0,1)),((0,1),(0,1))]),
    ([6],[3,3],0,0,[((0,1),(0,2)),((0,1),(0,2)),((1,1),(1,2))]),
    ([3,5],[3,5],1,0,[((0,1),(0,2)),((0,1),(0,2)),((2,1),(2,2)),((2,2),(1,2))]),
    ([5,5],[3,3,4],0,0,[((0,2),(0,2)),((0,2),(0,2)),((2,1),(3,3)),((1,1),(1,3)),((2,2),(2,3))]),
    ([3,3,8],[3,3,4,4],2,2,[((0,3),(0,4)),((0,3),(0,4)),((3,1),(1,4)),((3,2),(3,1)),((3,1),(2,4)),((2,3),(3,2)),((2,1),(1,2))]),
    ([3,4,7],[3,3,3,5],2,0,[((0,2),(0,4)),((0,2),(0,4)),((3,1),(2,4)),((3,3),(1,2)),((3,2),(3,4)),((2,1),(3,4)),((1,3),(2,3))]),
    ([3,3,10],[3,3,3,3,4],2,4,[((0,3),(0,1)),((0,3),(0,1)),((3,2),(2,4)),((3,3),(4,1)),((3,1),(2,5)),((3,2),(3,4)),((2,1),(2,3)),((1,3),(3,5))]),
    ([3,5,8],[3,3,3,3,4],2,0,[((0,2),(0,5)),((0,2),(0,5)),((2,3),(2,5)),((3,1),(4,3)),((3,1),(2,3)),((2,3),(4,5)),((2,1),(4,2)),((3,3),(1,3))]),
    ([3,3,3,7],[3,3,3,7],3,3,[((0,4),(0,4)),((0,4),(0,4)),((3,2),(3,1)),((4,1),(4,2)),((2,4),(3,2)),((3,4),(4,3)),((1,2),(2,1)),((3,1),(4,1))]),
    ([3,3,3,7],[3,3,5,5],3,2,[((0,4),(0,4)),((0,4),(0,4)),((3,1),(1,4)),((2,1),(1,2)),((2,4),(2,3)),((3,4),(4,3)),((2,3),(1,3)),((1,4),(4,2))]),
    ([3,3,5,5],[4,4,4,4],2,0,[((0,4),(0,2)),((0,4),(0,2)),((4,2),(4,3)),((4,1),(2,4)),((4,1),(3,2)),((2,3),(1,3)),((3,2),(4,1)),((1,3),(4,3))]),
    ([3,7,8],[3,3,3,3,3,3],2,0,[((0,2),(0,3)),((0,2),(0,3)),((3,1),(5,6)),((2,3),(2,4)),((2,1),(6,2)),((3,3),(5,1)),((3,2),(4,6)),((2,2),(3,4)),((3,1),(5,2))]),
    ([4,7,7],[3,3,3,3,3,3],1,0,[((0,3),(0,2)),((0,3),(0,2)),((1,3),(6,4)),((3,1),(4,3)),((2,1),(5,6)),((2,2),(1,5)),((3,2),(6,3)),((3,3),(4,2)),((2,1),(3,5))]),
    ([3,3,3,9],[3,3,3,4,5],3,3,[((0,1),(0,5)),((0,1),(0,5)),((3,4),(3,2)),((2,4),(4,1)),((1,4),(5,5)),((4,4),(2,5)),((4,2),(3,4)),((2,3),(3,1)),((4,3),(1,2))]),
    ([3,3,3,9],[3,3,4,4,4],3,2,[((0,4),(0,4)),((0,4),(0,4)),((2,4),(3,2)),((2,4),(5,3)),((4,1),(4,5)),((3,1),(5,1)),((4,3),(2,1)),((3,2),(5,2)),((4,1),(1,4))]),
    ([3,4,4,7],[3,3,3,3,6],3,0,[((0,3),(0,5)),((0,3),(0,5)),((4,4),(1,3)),((1,3),(4,5)),((1,4),(5,2)),((4,2),(3,2)),((1,2),(2,4)),((4,2),(5,3)),((2,3),(4,5))]),
    ([3,3,5,9],[3,3,3,3,4,4],3,0,[((0,3),(0,6)),((0,3),(0,6)),((4,3),(6,4)),((4,4),(1,2)),((4,2),(4,3)),((4,3),(6,5)),((2,3),(4,5)),((1,2),(5,3)),((1,4),(3,2)),((1,4),(5,2))]),
    ([3,3,7,7],[3,3,3,3,3,5],2,0,[((0,1),(0,6)),((0,1),(0,6)),((2,4),(5,4)),((3,4),(2,3)),((3,2),(2,5)),((4,1),(6,6)),((2,4),(2,4)),((4,3),(5,3)),((4,4),(6,4)),((3,3),(1,3))]),
    ([3,4,4,9],[3,3,3,3,3,5],1,5,[((0,4),(0,2)),((0,4),(0,2)),((2,3),(6,3)),((1,4),(1,4)),((1,4),(4,5)),((2,4),(6,3)),((1,3),(1,5)),((3,4),(5,3)),((4,4),(4,2)),((3,4),(6,1))]),
    ([4,4,5,7],[3,3,3,3,3,5],3,0,[((0,1),(0,6)),((0,1),(0,6)),((1,3),(6,5)),((2,4),(4,2)),((4,4),(3,1)),((1,2),(5,6)),((3,2),(5,2)),((3,4),(4,3)),((3,2),(4,6)),((4,3),(3,2))]),
    ([3,3,3,3,8],[3,3,3,3,8],4,0,[((0,2),(0,5)),((0,2),(0,5)),((5,1),(3,2)),((1,3),(2,5)),((3,5),(2,4)),((5,1),(5,3)),((4,3),(5,4)),((2,4),(5,5)),((5,5),(1,3)),((4,5),(5,4))]),
    ([3,3,3,3,8],[3,3,3,4,7],4,4,[((0,5),(0,5)),((0,5),(0,5)),((5,3),(5,1)),((1,2),(2,4)),((4,5),(5,3)),((2,3),(4,1)),((5,2),(1,2)),((4,1),(3,4)),((4,3),(5,4)),((5,1),(2,3))]),
    ([3,3,3,3,10],[3,3,3,3,5,5],4,0,[((0,2),(0,5)),((0,2),(0,5)),((3,1),(6,4)),((1,5),(3,6)),((4,5),(3,2)),((5,3),(2,6)),((1,4),(3,4)),((4,3),(2,4)),((5,5),(6,1)),((5,5),(6,5)),((5,2),(5,5))]),
    ([3,3,3,3,10],[3,3,3,4,4,5],4,0,[((0,5),(0,6)),((0,5),(0,6)),((3,1),(4,2)),((3,5),(2,6)),((1,5),(5,2)),((5,4),(5,3)),((5,5),(5,1)),((2,5),(6,3)),((2,3),(4,6)),((2,4),(3,4)),((4,1),(4,5))])
  ]

private theorem blockTable_ok : blockTable.all blockCertOk = true := by decide +kernel

private def blockKey (b : List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ × ℕ := (base11List b.1, base11List b.2.1)
private def blockKeys : List (ℕ × ℕ) := [(11,11),(1331,2),(122,122),(242,13),(161053,24),(14653,124),(19487173,15),(161173,15),(14644,14644),(14644,244),(244,44),(175693,6),(29293,6),(1771564,135),(1771564,35),(14664,1335),(1771684,26),(29284,126),(1771584,126),(14784,126),(161055,161055),(161055,14655),(19487175,246),(19487175,146)]
private theorem blockKeys_eq : blockKeys = blockTable.map blockKey := by decide +kernel
private theorem blockPairs_in_keys : ([(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)] : List (ℕ × ℕ)).all (fun pq => decide (pq ∈ blockKeys ∨ (pq.2, pq.1) ∈ blockKeys)) = true := by decide +kernel

private theorem block_of_goodCut {n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {A : Finset (Fin n)} {B : Finset (Fin m)}
    (hx : x ∉ A) (hy : y ∉ B)
    (hA : ∀ i ∈ A, 3 ≤ d i ∧ d i ≤ 10) (hB : ∀ j ∈ B, 3 ≤ t j ∧ t j ≤ 10)
    (hc : GoodCut d t A B) :
    ∃ w z, w ∈ A ∧ z ∈ B ∧
      Frame (A.card + B.card) (partDeg d A x w) (partDeg t B y z) x y w z := by
  obtain ⟨hle, sd, st, code⟩ := hc
  have hA0 : A.card ≠ 0 := by
    intro h0; have hAe := card_eq_zero.mp h0
    have hBe : B = ∅ := card_eq_zero.mp (by rw [hAe, sum_empty] at sd; omega)
    simp [hAe, hBe] at code
  have hB0 : B.card ≠ 0 := by
    intro h0; have hBe := card_eq_zero.mp h0
    have hAe : A = ∅ := card_eq_zero.mp (by rw [hBe, sum_empty] at st; omega)
    simp [hAe, hBe] at code
  have hAle : A.card ≤ 10 := by omega
  have hBle : B.card ≤ 10 := by omega
  have hok_all := List.all_eq_true.mp blockTable_ok
  set p := ∑ i ∈ A, 11 ^ (d i - 3)
  set q := ∑ j ∈ B, 11 ^ (t j - 3)
  have hmem_k : (min p q, max p q) ∈ blockKeys ∨ (max p q, min p q) ∈ blockKeys :=
    decide_eq_true_eq.mp (List.all_eq_true.mp blockPairs_in_keys _ code)
  have hmem_pq : (p, q) ∈ blockKeys ∨ (q, p) ∈ blockKeys := by
    rcases le_total p q with h | h
    · simpa [min_eq_left h, max_eq_right h] using hmem_k
    · rw [min_eq_right h, max_eq_left h] at hmem_k; exact hmem_k.symm
  rw [blockKeys_eq] at hmem_pq
  rcases hmem_pq with h | h
  · obtain ⟨b, hb, hbk⟩ := List.mem_map.mp h
    simp only [blockKey, Prod.mk.injEq] at hbk
    exact frame_of_block_entry b (hok_all b hb) hx hy hA hB hAle hBle hbk.1.symm hbk.2.symm
  · obtain ⟨b, hb, hbk⟩ := List.mem_map.mp h
    simp only [blockKey, Prod.mk.injEq] at hbk
    obtain ⟨z, w, hz, hw, hfr⟩ := frame_of_block_entry b (hok_all b hb) hy hx hB hA hBle hAle hbk.1.symm hbk.2.symm
    rw [Nat.add_comm] at hfr
    exact ⟨w, z, hw, hz, dualFrame hfr⟩

private def remTable : List (ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) :=
  [
    (2,3,[10],[3,6],0,1,[((1,1),(1,2)),((1,0),(0,2)),((1,0),(0,2)),((1,1),(1,1)),((1,1),(2,0))]),
    (2,3,[10],[4,5],0,1,[((0,1),(2,0)),((1,1),(2,1)),((1,0),(0,2)),((1,1),(0,1)),((1,1),(1,1))]),
    (2,4,[10],[3,5],0,1,[((0,1),(1,0)),((1,1),(2,2)),((1,1),(2,0)),((1,1),(1,0)),((1,0),(1,0))]),
    (2,4,[10],[4,4],0,0,[((0,1),(1,0)),((1,1),(2,2)),((1,0),(1,0)),((1,1),(2,0)),((1,1),(2,0))]),
    (2,5,[10],[3,4],0,1,[((1,1),(1,1)),((0,1),(2,0)),((1,0),(0,2)),((1,1),(1,0)),((1,1),(0,0))]),
    (3,3,[9],[3,6],0,1,[((0,1),(2,0)),((0,1),(2,0)),((1,1),(0,1)),((0,1),(2,2)),((1,1),(1,1))]),
    (3,3,[9],[4,5],0,1,[((1,1),(0,1)),((1,0),(0,2)),((1,1),(2,1)),((0,1),(0,1)),((1,0),(2,1))]),
    (3,4,[9],[3,5],0,1,[((1,0),(0,0)),((1,1),(1,2)),((1,1),(2,2)),((0,1),(1,0)),((0,1),(0,1))]),
    (3,4,[9],[4,4],0,0,[((0,1),(2,1)),((1,1),(0,2)),((1,1),(0,2)),((0,1),(0,1)),((1,0),(0,2))]),
    (3,5,[9],[3,4],0,1,[((1,0),(2,0)),((0,1),(2,1)),((0,1),(0,1)),((1,1),(0,0)),((1,1),(0,1))]),
    (2,3,[3,7],[9],1,0,[((2,1),(1,1)),((1,1),(1,1)),((2,2),(1,0)),((2,0),(0,1)),((2,0),(0,1))]),
    (2,3,[4,6],[9],1,0,[((1,2),(1,1)),((2,0),(1,0)),((2,1),(1,1)),((0,1),(1,0)),((2,1),(0,1))]),
    (2,3,[5,5],[9],0,0,[((1,2),(1,1)),((2,2),(1,1)),((1,0),(0,1)),((1,2),(0,1)),((2,0),(0,1))]),
    (2,4,[3,7],[8],1,0,[((2,0),(1,0)),((1,2),(1,1)),((2,2),(0,1)),((1,0),(1,0)),((1,2),(1,0))]),
    (2,4,[4,6],[8],1,0,[((1,2),(1,0)),((2,2),(1,1)),((1,0),(1,0)),((1,0),(1,0)),((1,2),(1,0))]),
    (2,4,[5,5],[8],0,0,[((2,1),(1,0)),((1,2),(1,1)),((2,0),(1,0)),((0,2),(1,0)),((1,2),(0,1))]),
    (2,5,[3,7],[7],1,0,[((2,1),(0,1)),((1,2),(1,1)),((1,0),(0,1)),((0,2),(1,0)),((2,2),(0,0))]),
    (2,5,[4,6],[7],1,0,[((0,2),(0,1)),((2,1),(0,0)),((1,1),(0,1)),((2,1),(1,1)),((0,2),(0,1))]),
    (2,5,[5,5],[7],0,0,[((2,0),(1,0)),((2,2),(0,0)),((1,0),(1,0)),((1,2),(1,0)),((2,1),(1,1))]),
    (3,3,[3,6],[9],1,0,[((0,1),(1,0)),((2,0),(1,0)),((1,2),(0,1)),((0,1),(1,1)),((2,2),(1,1))]),
    (3,3,[4,5],[9],1,0,[((1,0),(1,0)),((1,0),(1,1)),((2,1),(1,1)),((0,2),(1,0)),((2,1),(0,1))]),
    (3,4,[3,6],[8],1,0,[((2,0),(0,1)),((2,2),(0,1)),((0,1),(1,0)),((1,2),(1,0)),((0,1),(1,1))]),
    (3,4,[4,5],[8],1,0,[((1,0),(1,0)),((0,2),(1,1)),((1,2),(1,0)),((2,1),(1,0)),((0,1),(1,0))]),
    (3,5,[3,6],[7],1,0,[((2,1),(1,1)),((2,0),(0,0)),((2,0),(0,1)),((2,1),(1,0)),((1,0),(1,0))]),
    (3,5,[4,5],[7],1,0,[((1,2),(1,0)),((2,0),(0,1)),((0,1),(1,0)),((0,1),(0,0)),((2,1),(1,1))]),
    (2,4,[3,3,6],[10],2,0,[((2,0),(0,1)),((2,3),(1,0)),((3,1),(0,1)),((3,3),(1,1)),((2,1),(1,1)),((0,1),(1,0))]),
    (2,4,[3,4,5],[10],2,0,[((2,2),(1,1)),((1,3),(1,0)),((1,2),(0,1)),((0,2),(1,0)),((0,3),(1,0)),((3,1),(1,1))]),
    (2,4,[4,4,4],[10],0,0,[((3,0),(1,0)),((1,2),(1,0)),((3,3),(1,1)),((0,2),(1,0)),((1,3),(0,1)),((2,2),(1,1))]),
    (2,5,[3,3,6],[9],2,0,[((2,3),(0,1)),((3,1),(1,0)),((3,3),(1,0)),((2,1),(1,1)),((2,0),(1,0)),((1,0),(0,1))]),
    (2,5,[3,4,5],[9],2,0,[((1,2),(0,1)),((0,3),(1,0)),((3,1),(1,1)),((3,1),(1,0)),((2,2),(1,0)),((0,2),(1,0))]),
    (2,5,[4,4,4],[9],0,0,[((2,0),(1,0)),((1,3),(0,1)),((3,1),(1,0)),((2,2),(1,1)),((3,2),(1,0)),((0,3),(0,1))]),
    (3,4,[3,3,5],[10],2,0,[((2,3),(1,1)),((1,2),(1,0)),((2,3),(0,1)),((3,0),(1,0)),((1,0),(1,1)),((0,1),(1,0))]),
    (3,4,[3,4,4],[10],1,0,[((1,3),(0,1)),((1,0),(1,1)),((3,3),(1,1)),((0,1),(1,0)),((3,2),(1,0)),((0,2),(1,0))]),
    (3,5,[3,3,5],[9],2,0,[((3,0),(1,1)),((1,2),(1,0)),((0,1),(1,0)),((3,3),(1,1)),((0,2),(1,0)),((1,2),(0,0))]),
    (3,5,[3,4,4],[9],1,0,[((3,0),(0,1)),((2,1),(1,1)),((3,1),(1,0)),((1,0),(0,1)),((2,3),(1,1)),((3,0),(0,0))]),
    (2,3,[3,9],[3,8],1,1,[((2,2),(2,2)),((1,0),(0,2)),((1,2),(0,1)),((1,2),(1,2)),((2,2),(2,1)),((0,2),(0,2))]),
    (2,3,[3,9],[4,7],1,1,[((1,2),(2,0)),((2,0),(0,1)),((1,0),(1,0)),((2,2),(2,2)),((2,2),(2,1)),((2,1),(2,1))]),
    (2,3,[3,9],[5,6],1,1,[((2,0),(1,0)),((1,2),(1,2)),((1,2),(1,2)),((2,2),(1,0)),((2,1),(2,2)),((2,0),(1,0))]),
    (2,3,[4,8],[3,8],1,1,[((2,1),(2,2)),((1,2),(2,1)),((2,1),(0,1)),((1,0),(0,2)),((0,2),(2,0)),((2,2),(1,2))]),
    (2,3,[4,8],[5,6],1,1,[((2,0),(0,1)),((2,2),(0,2)),((2,0),(0,1)),((1,2),(1,2)),((1,1),(2,1)),((2,1),(2,1))]),
    (2,3,[5,7],[3,8],1,1,[((2,0),(2,0)),((2,1),(2,1)),((1,1),(2,2)),((2,2),(1,2)),((2,1),(0,1)),((0,1),(2,0))]),
    (2,3,[5,7],[4,7],1,1,[((2,0),(1,0)),((1,2),(0,2)),((2,1),(2,1)),((2,2),(2,2)),((1,0),(0,1)),((1,1),(2,1))]),
    (2,3,[5,7],[5,6],1,1,[((0,2),(1,0)),((2,2),(2,2)),((1,2),(2,1)),((1,1),(1,1)),((0,1),(0,1)),((2,1),(0,2))]),
    (2,3,[6,6],[3,8],0,1,[((2,1),(0,2)),((1,0),(1,0)),((1,2),(2,1)),((2,1),(2,2)),((2,0),(1,0)),((2,2),(2,2))]),
    (2,3,[6,6],[4,7],0,1,[((0,1),(0,2)),((2,2),(1,1)),((0,2),(0,2)),((1,2),(1,2)),((2,1),(0,2)),((1,2),(2,1))]),
    (2,3,[6,6],[5,6],0,1,[((2,1),(2,0)),((2,1),(2,2)),((0,2),(0,1)),((0,1),(0,1)),((2,1),(2,1)),((2,2),(1,1))]),
    (2,4,[3,9],[3,7],1,1,[((1,2),(1,2)),((0,2),(2,0)),((2,2),(2,2)),((1,0),(2,0)),((2,1),(0,1)),((2,2),(1,0))]),
    (2,4,[3,9],[4,6],1,1,[((1,0),(0,2)),((2,2),(2,1)),((1,2),(2,1)),((1,2),(1,0)),((2,0),(0,2)),((2,2),(0,1))]),
    (2,4,[3,9],[5,5],1,0,[((0,2),(0,1)),((2,2),(0,0)),((2,2),(2,1)),((1,1),(2,2)),((1,2),(2,2)),((0,2),(1,0))]),
    (2,4,[4,8],[3,7],1,1,[((2,2),(1,1)),((1,0),(2,0)),((1,2),(2,0)),((2,2),(1,2)),((0,1),(2,0)),((2,1),(2,0))]),
    (2,4,[4,8],[5,5],1,0,[((1,0),(0,1)),((2,2),(0,2)),((1,2),(2,2)),((2,1),(0,2)),((2,0),(0,1)),((2,1),(2,1))]),
    (2,4,[5,7],[3,7],1,1,[((2,1),(2,0)),((1,2),(1,2)),((0,1),(1,0)),((1,1),(2,0)),((2,2),(2,2)),((0,2),(1,0))]),
    (2,4,[5,7],[4,6],1,1,[((1,2),(0,1)),((2,2),(2,1)),((1,0),(0,2)),((0,2),(0,2)),((1,1),(1,0)),((2,1),(1,2))]),
    (2,4,[5,7],[5,5],1,0,[((1,1),(2,0)),((2,0),(2,0)),((2,2),(1,2)),((1,0),(2,0)),((2,1),(0,1)),((2,1),(1,2))]),
    (2,4,[6,6],[3,7],0,1,[((0,1),(0,2)),((2,1),(2,2)),((2,0),(0,2)),((1,2),(1,2)),((2,2),(0,1)),((2,1),(0,1))]),
    (2,4,[6,6],[4,6],0,1,[((2,1),(0,2)),((2,0),(1,0)),((2,1),(2,1)),((1,2),(2,2)),((2,0),(1,0)),((1,2),(0,1))]),
    (2,4,[6,6],[5,5],0,0,[((2,2),(2,0)),((2,1),(2,0)),((2,1),(1,2)),((0,2),(1,0)),((1,0),(0,1)),((1,2),(2,2))]),
    (2,5,[3,9],[3,6],1,1,[((2,2),(2,2)),((2,2),(0,0)),((0,1),(1,0)),((2,1),(1,2)),((2,0),(0,1)),((2,1),(2,0))]),
    (2,5,[3,9],[4,5],1,1,[((2,0),(1,0)),((2,1),(2,0)),((2,1),(1,2)),((0,1),(0,1)),((2,2),(2,0)),((2,2),(0,1))]),
    (2,5,[4,8],[3,6],1,1,[((2,1),(2,1)),((2,2),(0,0)),((1,2),(0,2)),((1,0),(0,1)),((1,2),(2,2)),((2,0),(0,1))]),
    (2,5,[5,7],[3,6],1,1,[((0,1),(0,2)),((1,2),(2,1)),((2,2),(0,1)),((0,1),(0,2)),((2,1),(0,1)),((2,1),(2,0))]),
    (2,5,[5,7],[4,5],1,1,[((2,2),(0,2)),((2,1),(2,1)),((0,1),(0,1)),((1,2),(2,0)),((1,1),(1,0)),((2,0),(1,0))]),
    (2,5,[6,6],[3,6],0,1,[((2,0),(0,2)),((0,1),(0,2)),((2,1),(1,2)),((1,2),(1,0)),((2,1),(0,0)),((2,2),(1,2))]),
    (2,5,[6,6],[4,5],0,1,[((1,0),(1,0)),((1,2),(0,2)),((2,1),(0,0)),((1,2),(2,1)),((0,2),(0,1)),((2,2),(1,2))]),
    (3,3,[3,8],[3,8],1,1,[((1,2),(2,0)),((2,2),(2,1)),((0,2),(1,2)),((2,0),(1,0)),((1,2),(2,2)),((1,0),(0,2))]),
    (3,3,[3,8],[4,7],1,1,[((1,0),(2,0)),((1,2),(1,2)),((0,2),(0,1)),((2,1),(1,0)),((0,2),(2,1)),((2,2),(2,2))]),
    (3,3,[3,8],[5,6],1,1,[((0,1),(1,0)),((2,2),(2,2)),((0,2),(1,1)),((2,1),(0,2)),((2,0),(1,0)),((2,1),(1,2))]),
    (3,3,[4,7],[3,8],1,1,[((1,2),(1,2)),((0,1),(2,0)),((2,2),(2,2)),((1,0),(1,2)),((2,1),(0,2)),((2,0),(0,1))]),
    (3,3,[4,7],[5,6],1,1,[((2,1),(2,0)),((0,2),(2,1)),((0,1),(1,0)),((2,1),(1,1)),((2,0),(2,0)),((1,2),(2,1))]),
    (3,3,[5,6],[3,8],1,1,[((0,2),(0,2)),((1,2),(0,2)),((0,1),(1,0)),((2,2),(2,2)),((1,1),(2,1)),((0,1),(1,2))]),
    (3,3,[5,6],[4,7],1,1,[((1,2),(1,2)),((0,1),(1,0)),((0,1),(2,1)),((2,0),(2,0)),((1,2),(2,1)),((1,2),(2,0))]),
    (3,3,[5,6],[5,6],1,1,[((0,1),(0,2)),((2,2),(1,2)),((1,1),(0,1)),((0,2),(2,1)),((1,2),(2,1)),((0,1),(1,0))]),
    (3,4,[3,8],[3,7],1,1,[((2,1),(1,2)),((2,1),(2,0)),((0,1),(0,1)),((2,0),(2,0)),((2,2),(2,0)),((0,2),(2,1))]),
    (3,4,[3,8],[4,6],1,1,[((0,2),(0,1)),((2,1),(0,2)),((0,2),(1,2)),((0,2),(0,2)),((1,2),(2,1)),((1,2),(0,1))]),
    (3,4,[3,8],[5,5],1,0,[((1,0),(2,1)),((2,1),(1,2)),((2,0),(2,0)),((2,2),(0,0)),((0,2),(0,1)),((2,1),(2,2))]),
    (3,4,[4,7],[3,7],1,1,[((2,2),(0,2)),((2,1),(2,2)),((1,2),(1,0)),((2,0),(1,0)),((1,0),(2,1)),((0,1),(2,0))]),
    (3,4,[4,7],[5,5],1,0,[((2,1),(1,2)),((1,0),(2,1)),((1,2),(2,0)),((1,2),(2,0)),((0,2),(1,0)),((2,0),(0,2))]),
    (3,4,[5,6],[3,7],1,1,[((0,1),(1,0)),((1,2),(2,0)),((1,1),(2,1)),((2,2),(0,2)),((0,1),(2,1)),((2,0),(2,0))]),
    (3,4,[5,6],[4,6],1,1,[((1,1),(0,0)),((0,2),(1,2)),((1,0),(0,1)),((2,1),(2,1)),((1,0),(2,0)),((2,2),(1,2))]),
    (3,4,[5,6],[5,5],1,0,[((0,1),(0,1)),((2,1),(1,0)),((1,2),(0,2)),((2,0),(2,1)),((2,1),(2,2)),((1,0),(2,0))]),
    (3,5,[3,8],[3,6],1,1,[((0,2),(1,0)),((1,2),(1,0)),((1,2),(2,0)),((2,0),(2,0)),((2,2),(0,2)),((0,1),(1,2))]),
    (3,5,[3,8],[4,5],1,1,[((1,0),(1,0)),((2,2),(1,2)),((1,2),(0,0)),((2,1),(1,0)),((0,2),(0,2)),((2,0),(1,2))]),
    (3,5,[4,7],[3,6],1,1,[((2,0),(0,0)),((2,1),(2,2)),((2,1),(1,2)),((0,2),(0,1)),((1,0),(1,0)),((1,2),(2,0))]),
    (3,5,[5,6],[3,6],1,1,[((2,2),(1,2)),((0,0),(0,0)),((2,1),(1,2)),((1,1),(2,0)),((2,1),(1,2)),((1,0),(0,0))]),
    (3,5,[5,6],[4,5],1,1,[((2,1),(2,1)),((1,1),(2,0)),((2,0),(1,0)),((1,2),(2,1)),((0,2),(1,0)),((1,0),(0,0))])
  ]

private theorem remTable_ok : remTable.all remCertOk = true := by decide +kernel

private def remKey (c : ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))) : ℕ × ℕ × ℕ × ℕ :=
  (c.1, c.2.1, base11List c.2.2.1, base11List c.2.2.2.1)

private def remKeys : List (ℕ × ℕ × ℕ × ℕ) :=
  [(2,3,19487171,1332),(2,3,19487171,132),(2,4,19487171,122),(2,4,19487171,22),(2,5,19487171,12),(3,3,1771561,1332),(3,3,1771561,132),(3,4,1771561,122),(3,4,1771561,22),(3,5,1771561,12),(2,3,14642,1771561),(2,3,1342,1771561),(2,3,242,1771561),(2,4,14642,161051),(2,4,1342,161051),(2,4,242,161051),(2,5,14642,14641),(2,5,1342,14641),(2,5,242,14641),(3,3,1332,1771561),(3,3,132,1771561),(3,4,1332,161051),(3,4,132,161051),(3,5,1332,14641),(3,5,132,14641),(2,4,1333,19487171),(2,4,133,19487171),(2,4,33,19487171),(2,5,1333,1771561),(2,5,133,1771561),(2,5,33,1771561),(3,4,123,19487171),(3,4,23,19487171),(3,5,123,1771561),(3,5,23,1771561),(2,3,1771562,161052),(2,3,1771562,14652),(2,3,1771562,1452),(2,3,161062,161052),(2,3,161062,1452),(2,3,14762,161052),(2,3,14762,14652),(2,3,14762,1452),(2,3,2662,161052),(2,3,2662,14652),(2,3,2662,1452),(2,4,1771562,14642),(2,4,1771562,1342),(2,4,1771562,242),(2,4,161062,14642),(2,4,161062,242),(2,4,14762,14642),(2,4,14762,1342),(2,4,14762,242),(2,4,2662,14642),(2,4,2662,1342),(2,4,2662,242),(2,5,1771562,1332),(2,5,1771562,132),(2,5,161062,1332),(2,5,14762,1332),(2,5,14762,132),(2,5,2662,1332),(2,5,2662,132),(3,3,161052,161052),(3,3,161052,14652),(3,3,161052,1452),(3,3,14652,161052),(3,3,14652,1452),(3,3,1452,161052),(3,3,1452,14652),(3,3,1452,1452),(3,4,161052,14642),(3,4,161052,1342),(3,4,161052,242),(3,4,14652,14642),(3,4,14652,242),(3,4,1452,14642),(3,4,1452,1342),(3,4,1452,242),(3,5,161052,1332),(3,5,161052,132),(3,5,14652,1332),(3,5,1452,1332),(3,5,1452,132)]

private theorem remKeys_eq : remKeys = remTable.map remKey := by decide +kernel

private def allLe1Ok : Bool :=
  ([2, 3] : List ℕ).all fun dx =>
    ([3, 4, 5] : List ℕ).all fun ty =>
      (List.range 8).all fun a =>
        (List.range 8).all fun b =>
          (List.range 8).all fun c =>
            let d1 := a + 3; let d2 := b + 3; let d3 := c + 3
            (if dx + d1 == 12 && ty + d2 + d3 == 12 then decide ((dx, ty, 11 ^ a, 11 ^ b + 11 ^ c) ∈ remKeys) else true) &&
            (if ty + d1 == 12 && dx + d2 + d3 == 12 then decide ((dx, ty, 11 ^ b + 11 ^ c, 11 ^ a) ∈ remKeys) else true)

private def allLe1_3Ok : Bool :=
  ([2, 3] : List ℕ).all fun dx =>
    ([3, 4, 5] : List ℕ).all fun ty =>
      (List.range 8).all fun a =>
        (List.range 8).all fun b =>
          (List.range 8).all fun c =>
            (List.range 8).all fun r =>
              let t1 := a + 3; let d1 := b + 3; let d2 := c + 3; let d3 := r + 3
              if ty + t1 == 14 && dx + d1 + d2 + d3 == 14 then
                decide ((dx, ty, 11 ^ b + 11 ^ c + 11 ^ r, 11 ^ a) ∈ remKeys)
              else true

private def allE6Ok : Bool :=
  let badPairs : List (ℕ × ℕ) := [(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)]
  ([2, 3] : List ℕ).all fun dx =>
    ([3, 4, 5] : List ℕ).all fun ty =>
      (List.range 8).all fun a =>
        (List.range 8).all fun b =>
          (List.range 8).all fun c =>
            (List.range 8).all fun r =>
              let d1 := a + 3; let d2 := b + 3; let t1 := c + 3; let t2 := r + 3
              if dx + d1 + d2 == 14 && ty + t1 + t2 == 14 then
                let pA := 11 ^ a + 11 ^ b
                let pB := 11 ^ c + 11 ^ r
                let hasCut :=
                  (d1 == 4 && t1 == 4 && decide ((min (11 ^ a) (11 ^ c), max (11 ^ a) (11 ^ c)) ∈ badPairs)) ||
                  (d1 == 4 && t2 == 4 && decide ((min (11 ^ a) (11 ^ r), max (11 ^ a) (11 ^ r)) ∈ badPairs)) ||
                  (d2 == 4 && t1 == 4 && decide ((min (11 ^ b) (11 ^ c), max (11 ^ b) (11 ^ c)) ∈ badPairs)) ||
                  (d2 == 4 && t2 == 4 && decide ((min (11 ^ b) (11 ^ r), max (11 ^ b) (11 ^ r)) ∈ badPairs)) ||
                  (d1 == 6 && t1 + t2 == 6 && decide ((min (11 ^ a) pB, max (11 ^ a) pB) ∈ badPairs)) ||
                  (d2 == 6 && t1 + t2 == 6 && decide ((min (11 ^ b) pB, max (11 ^ b) pB) ∈ badPairs)) ||
                  (d1 + d2 == 6 && t1 == 6 && decide ((min pA (11 ^ c), max pA (11 ^ c)) ∈ badPairs)) ||
                  (d1 + d2 == 6 && t2 == 6 && decide ((min pA (11 ^ r), max pA (11 ^ r)) ∈ badPairs)) ||
                  (d1 + d2 == 8 && t1 + t2 == 8 && decide ((min pA pB, max pA pB) ∈ badPairs))
                hasCut || decide ((dx, ty, pA, pB) ∈ remKeys)
              else true

private theorem allLe1Ok_true : allLe1Ok = true := by decide +kernel
private theorem allLe1_3Ok_true : allLe1_3Ok = true := by decide +kernel
private theorem allE6Ok_true : allE6Ok = true := by decide +kernel

private theorem frame_of_key {n m : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)} {e : ℕ}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (hS : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (hT : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10)
    (hSle : S.card ≤ 10) (hTle : T.card ≤ 10)
    (hmem : (d x, t y, ∑ i ∈ S, 11 ^ (d i - 3), ∑ j ∈ T, 11 ^ (t j - 3)) ∈ remTable.map remKey) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  obtain ⟨c, hc, hkey⟩ := List.mem_map.mp hmem
  simp only [remKey, Prod.mk.injEq] at hkey
  exact frame_of_rem_entry c (List.all_eq_true.mp remTable_ok c hc) hx hy he
    hkey.1.symm hkey.2.1.symm hS hT hSle hTle hkey.2.2.1.symm hkey.2.2.2.symm

private theorem solve_small_le1_or_e6 {n m e : ℕ} {d : Fin n → ℕ} {t : Fin m → ℕ}
    {x : Fin n} {y : Fin m} {S : Finset (Fin n)} {T : Finset (Fin m)}
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e + 1)) (st : t y + ∑ j ∈ T, t j = 2 * (e + 1))
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (hS : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (hT : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10)
    (nocut : ¬ ∃ A ⊆ S, ∃ B ⊆ T, GoodCut d t A B)
    (hcase : S.card ≤ 1 ∨ T.card ≤ 1 ∨ e ≤ 6) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  have hSpos : 0 < S.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at sd; omega
  have hTpos : 0 < T.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at st; omega
  have hdx_mem : d x ∈ ([2, 3] : List ℕ) := by simp; omega
  have hty_mem : t y ∈ ([3, 4, 5] : List ℕ) := by simp; omega
  by_cases h11 : S.card = 1 ∧ T.card = 1
  · obtain ⟨u, rfl⟩ := card_eq_one.mp h11.1
    obtain ⟨v, rfl⟩ := card_eq_one.mp h11.2
    have ee : e = 4 := by simp at he; omega
    subst e
    simp only [mem_singleton] at hx hy
    rw [sum_singleton] at sd st
    refine ⟨u, v, mem_singleton_self _, mem_singleton_self _, box hx hy (fourTests _ _ dx dx' ty ty') ?_ ?_⟩
    · intro i
      by_cases h : i = x
      · subst i; simp [remDeg, hx]
      by_cases g : i = u
      · subst i; simp [remDeg, h]; omega
      simp [remDeg, h, g]
    · intro j
      by_cases h : j = y
      · subst j; simp [remDeg, hy]
      by_cases g : j = v
      · subst j; simp [remDeg, h]; omega
      simp [remDeg, h, g]
  have hsum_le_S : ∑ i ∈ S, d i ≤ 10 * S.card := by
    calc ∑ i ∈ S, d i ≤ ∑ _i ∈ S, 10 := Finset.sum_le_sum fun i hi => (hS i hi).2
      _ = 10 * S.card := by simp [Nat.mul_comm]
  have hsum_le_T : ∑ j ∈ T, t j ≤ 10 * T.card := by
    calc ∑ j ∈ T, t j ≤ ∑ _j ∈ T, 10 := Finset.sum_le_sum fun j hj => (hT j hj).2
      _ = 10 * T.card := by simp [Nat.mul_comm]
  have hcases3 : (S.card = 1 ∧ T.card = 2) ∨ (S.card = 2 ∧ T.card = 1) ∨
      (S.card = 3 ∧ T.card = 1) ∨ (S.card = 2 ∧ T.card = 2) := by omega
  rcases hcases3 with ⟨hSc, hTc⟩ | ⟨hSc, hTc⟩ | ⟨hSc, hTc⟩ | ⟨hSc, hTc⟩
  · obtain ⟨i1, hSeq⟩ := card_eq_one.mp hSc
    obtain ⟨j1, j2, hjne, hTeq⟩ := card_eq_two.mp hTc
    have hi1 : i1 ∈ S := by simp [hSeq]
    have hj1 : j1 ∈ T := by simp [hTeq]
    have hj2 : j2 ∈ T := by simp [hTeq]
    have h1 := hS i1 hi1; have h2 := hT j1 hj1; have h3 := hT j2 hj2
    have sd' : d x + d i1 = 12 := by rw [hSeq, sum_singleton] at sd; omega
    have st' : t y + t j1 + t j2 = 12 := by rw [hTeq, sum_pair hjne] at st; omega
    have hall := allLe1Ok_true
    simp only [allLe1Ok, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hall
    have hkey := (hall (d x) hdx_mem (t y) hty_mem (d i1 - 3) (by omega)
      (t j1 - 3) (by omega) (t j2 - 3) (by omega)).1
    have hcond : (d x + (d i1 - 3 + 3) == 12) = true ∧ (t y + (t j1 - 3 + 3) + (t j2 - 3 + 3) == 12) = true := by
      simp only [beq_iff_eq]; omega
    rw [if_pos hcond, decide_eq_true_eq, remKeys_eq] at hkey
    refine frame_of_key hx hy he hS hT (by omega) (by omega) ?_
    rwa [hSeq, sum_singleton, hTeq, sum_pair hjne]
  · obtain ⟨j1, hTeq⟩ := card_eq_one.mp hTc
    obtain ⟨i1, i2, hine, hSeq⟩ := card_eq_two.mp hSc
    have hj1 : j1 ∈ T := by simp [hTeq]
    have hi1 : i1 ∈ S := by simp [hSeq]
    have hi2 : i2 ∈ S := by simp [hSeq]
    have h1 := hT j1 hj1; have h2 := hS i1 hi1; have h3 := hS i2 hi2
    have st' : t y + t j1 = 12 := by rw [hTeq, sum_singleton] at st; omega
    have sd' : d x + d i1 + d i2 = 12 := by rw [hSeq, sum_pair hine] at sd; omega
    have hall := allLe1Ok_true
    simp only [allLe1Ok, List.all_eq_true, List.mem_range, Bool.and_eq_true] at hall
    have hkey := (hall (d x) hdx_mem (t y) hty_mem (t j1 - 3) (by omega)
      (d i1 - 3) (by omega) (d i2 - 3) (by omega)).2
    have hcond : (t y + (t j1 - 3 + 3) == 12) = true ∧ (d x + (d i1 - 3 + 3) + (d i2 - 3 + 3) == 12) = true := by
      simp only [beq_iff_eq]; omega
    rw [if_pos hcond, decide_eq_true_eq, remKeys_eq] at hkey
    refine frame_of_key hx hy he hS hT (by omega) (by omega) ?_
    rwa [hSeq, sum_pair hine, hTeq, sum_singleton]
  · obtain ⟨j1, hTeq⟩ := card_eq_one.mp hTc
    obtain ⟨i1, S1, hi1S1, hSeq, hS1c⟩ := Finset.card_eq_succ.mp hSc
    obtain ⟨i2, i3, hine23, hS1eq⟩ := card_eq_two.mp hS1c
    have hSfull : S = insert i1 {i2, i3} := by rw [← hSeq, hS1eq]
    have hi12 : i1 ≠ i2 := fun h => hi1S1 (by simp [hS1eq, h])
    have hi13 : i1 ≠ i3 := fun h => hi1S1 (by simp [hS1eq, h])
    have hi1 : i1 ∈ S := by simp [hSfull]
    have hi2 : i2 ∈ S := by simp [hSfull]
    have hi3 : i3 ∈ S := by simp [hSfull]
    have hj1 : j1 ∈ T := by simp [hTeq]
    have h1 := hT j1 hj1; have h2 := hS i1 hi1; have h3 := hS i2 hi2; have h4 := hS i3 hi3
    have st' : t y + t j1 = 14 := by rw [hTeq, sum_singleton] at st; omega
    have sd' : d x + d i1 + d i2 + d i3 = 14 := by
      rw [hSfull, sum_insert (by simp [hi12, hi13]), sum_pair hine23] at sd; omega
    have hall := allLe1_3Ok_true
    simp only [allLe1_3Ok, List.all_eq_true, List.mem_range] at hall
    have hkey := hall (d x) hdx_mem (t y) hty_mem (t j1 - 3) (by omega)
      (d i1 - 3) (by omega) (d i2 - 3) (by omega) (d i3 - 3) (by omega)
    have hcond : (t y + (t j1 - 3 + 3) == 14 && d x + (d i1 - 3 + 3) + (d i2 - 3 + 3) + (d i3 - 3 + 3) == 14) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; omega
    rw [if_pos hcond, decide_eq_true_eq, remKeys_eq] at hkey
    refine frame_of_key hx hy he hS hT (by omega) (by omega) ?_
    rw [hSfull, sum_insert (by simp [hi12, hi13]), sum_pair hine23, hTeq, sum_singleton, ← add_assoc]
    exact hkey
  · obtain ⟨i1, i2, hine, hSeq⟩ := card_eq_two.mp hSc
    obtain ⟨j1, j2, hjne, hTeq⟩ := card_eq_two.mp hTc
    have hi1 : i1 ∈ S := by simp [hSeq]
    have hi2 : i2 ∈ S := by simp [hSeq]
    have hj1 : j1 ∈ T := by simp [hTeq]
    have hj2 : j2 ∈ T := by simp [hTeq]
    have h1 := hS i1 hi1; have h2 := hS i2 hi2; have h3 := hT j1 hj1; have h4 := hT j2 hj2
    have sd' : d x + d i1 + d i2 = 14 := by rw [hSeq, sum_pair hine] at sd; omega
    have st' : t y + t j1 + t j2 = 14 := by rw [hTeq, sum_pair hjne] at st; omega
    have hall := allE6Ok_true
    simp only [allE6Ok, List.all_eq_true, List.mem_range] at hall
    have hkey := hall (d x) hdx_mem (t y) hty_mem (d i1 - 3) (by omega)
      (d i2 - 3) (by omega) (t j1 - 3) (by omega) (t j2 - 3) (by omega)
    have hcond : (d x + (d i1 - 3 + 3) + (d i2 - 3 + 3) == 14 && t y + (t j1 - 3 + 3) + (t j2 - 3 + 3) == 14) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]; omega
    rw [if_pos hcond] at hkey
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, remKeys_eq] at hkey
    have hnocut : ∀ (A : Finset (Fin n)) (B : Finset (Fin m)), A ⊆ S → B ⊆ T →
        (∑ i ∈ A, d i) = 2 * (A.card + B.card) → (∑ j ∈ B, t j) = 2 * (A.card + B.card) →
        (min (∑ i ∈ A, 11 ^ (d i - 3)) (∑ j ∈ B, 11 ^ (t j - 3)),
         max (∑ i ∈ A, 11 ^ (d i - 3)) (∑ j ∈ B, 11 ^ (t j - 3))) ∉ [(2,1331),(6,29293),(6,175693),(11,11),(13,242),(15,161173),(15,19487173),(24,161053),(26,1771684),(35,1771564),(44,244),(122,122),(124,14653),(126,14784),(126,29284),(126,1771584),(135,1771564),(146,19487175),(244,14644),(246,19487175),(1335,14664),(14644,14644),(14655,161055),(161055,161055)] := by
      intro A B hAS hBT hsd hst hbp
      have hABle : A.card + B.card ≤ 11 := by
        have := card_le_card hAS; have := card_le_card hBT; omega
      exact nocut ⟨A, hAS, B, hBT, hABle, hsd, hst, hbp⟩
    have hmem : (d x, t y, 11 ^ (d i1 - 3) + 11 ^ (d i2 - 3), 11 ^ (t j1 - 3) + 11 ^ (t j2 - 3)) ∈ remTable.map remKey := by
      rcases hkey with hcut | h
      · exfalso
        rcases hcut with (((((((⟨⟨ha1, hc1⟩, hbp⟩ | ⟨⟨ha1, hr1⟩, hbp⟩) | ⟨⟨hb1, hc1⟩, hbp⟩) | ⟨⟨hb1, hr1⟩, hbp⟩) |
          ⟨⟨ha1, hcr⟩, hbp⟩) | ⟨⟨hb1, hcr⟩, hbp⟩) | ⟨⟨hab, hc1⟩, hbp⟩) | ⟨⟨hab, hr1⟩, hbp⟩) | ⟨⟨hab, hcr⟩, hbp⟩
        · exact hnocut {i1} {j1} (by simp [hSeq]) (by simp [hTeq]) (by simp; omega) (by simp; omega) (by simpa using hbp)
        · exact hnocut {i1} {j2} (by simp [hSeq]) (by simp [hTeq]) (by simp; omega) (by simp; omega) (by simpa using hbp)
        · exact hnocut {i2} {j1} (by simp [hSeq]) (by simp [hTeq]) (by simp; omega) (by simp; omega) (by simpa using hbp)
        · exact hnocut {i2} {j2} (by simp [hSeq]) (by simp [hTeq]) (by simp; omega) (by simp; omega) (by simpa using hbp)
        · exact hnocut {i1} {j1, j2} (by simp [hSeq]) (by simp [hTeq]) (by simp [card_pair hjne]; omega) (by simp [sum_pair hjne, card_pair hjne]; omega) (by simpa [sum_pair hjne] using hbp)
        · exact hnocut {i2} {j1, j2} (by simp [hSeq]) (by simp [hTeq]) (by simp [card_pair hjne]; omega) (by simp [sum_pair hjne, card_pair hjne]; omega) (by simpa [sum_pair hjne] using hbp)
        · exact hnocut {i1, i2} {j1} (by simp [hSeq]) (by simp [hTeq]) (by simp [sum_pair hine, card_pair hine]; omega) (by simp [card_pair hine]; omega) (by simpa [sum_pair hine] using hbp)
        · exact hnocut {i1, i2} {j2} (by simp [hSeq]) (by simp [hTeq]) (by simp [sum_pair hine, card_pair hine]; omega) (by simp [card_pair hine]; omega) (by simpa [sum_pair hine] using hbp)
        · exact hnocut {i1, i2} {j1, j2} (by simp [hSeq]) (by simp [hTeq]) (by simp [sum_pair hine, card_pair hine, card_pair hjne]; omega) (by simp [sum_pair hjne, card_pair hine, card_pair hjne]; omega) (by simpa [sum_pair hine, sum_pair hjne] using hbp)
      · exact h
    refine frame_of_key hx hy he hS hT (by omega) (by omega) ?_
    rwa [hSeq, sum_pair hine, hTeq, sum_pair hjne]

private theorem grow (h1 : H1) (h2 : H2) (h3 : H3)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (e : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) (hx : x ∉ S) (hy : y ∉ T)
    (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e + 1)) (st : t y + ∑ j ∈ T, t j = 2 * (e + 1))
    (hd : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (ht : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  induction e using Nat.strong_induction_on generalizing S T with
  | _ e ih =>
    by_cases cut : ∃ A ⊆ S, ∃ B ⊆ T, GoodCut d t A B
    · obtain ⟨A, ha, B, hb, hc⟩ := cut
      have xa : x ∉ A := fun h => hx (ha h)
      have yb : y ∉ B := fun h => hy (hb h)
      have make (u v) (hu : u ∉ A) (hv : v ∉ B) :
          ∃ w z, w ∈ A ∧ z ∈ B ∧
            Frame (A.card + B.card) (partDeg d A u w) (partDeg t B v z) u v w z :=
        block_of_goodCut hu hv (fun i hi => hd i (ha hi)) (fun j hj => ht j (hb hj)) hc
      have pos : 0 < A.card + B.card := by
        obtain ⟨w, _, hw, _, _⟩ := make x y xa yb
        have : 0 < A.card := card_pos.mpr ⟨w, hw⟩
        omega
      have sa := card_le_card ha
      have sb := card_le_card hb
      have ca := card_sdiff_of_subset ha
      have cb := card_sdiff_of_subset hb
      have da := sum_sdiff (f := d) ha
      have db := sum_sdiff (f := t) hb
      have hda := hc.2.1
      have hdb := hc.2.2.1
      have sub : ∀ i ∈ S \ A, i ∈ S := fun _ h => (mem_sdiff.mp h).1
      have sub' : ∀ j ∈ T \ B, j ∈ T := fun _ h => (mem_sdiff.mp h).1
      obtain ⟨u, v, hu, hv, L⟩ := ih (e - (A.card + B.card)) (by omega) (S \ A) (T \ B)
        (fun h => hx (sub x h)) (fun h => hy (sub' y h)) (by omega) (by omega) (by omega)
        (fun i hi => hd i (sub i hi)) (fun j hj => ht j (sub' j hj))
      obtain ⟨w, z, hw, hz, R⟩ := make u v (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2
      have g := joinFrames L R (separate hx ha) (separate hy hb)
      rw [restore hx ha hu hw hd, restore hy hb hv hz ht,
        show A.card + B.card + (e - (A.card + B.card)) = e by omega] at g
      exact ⟨w, z, ha hw, hb hz, g⟩
    by_cases hsm : S.card ≤ 1 ∨ T.card ≤ 1 ∨ e ≤ 6
    · exact solve_small_le1_or_e6 hx hy he sd st dx dx' ty ty' hd ht cut hsm
    push Not at hsm
    by_cases he10 : e ≤ 10
    · exact h1 n m e d t x y S T hx hy he hsm.1 hsm.2.1 (by omega) he10 sd st dx dx' ty ty' hd ht cut
    by_cases hmix : ((∃ i ∈ S, d i = 3) ∨ ∃ j ∈ T, t j = 3) ∧ ((∃ i ∈ S, 7 ≤ d i) ∨ ∃ j ∈ T, 7 ≤ t j)
    · exact h2 n m e d t x y S T hx hy he hsm.1 hsm.2.1 (by omega) (by omega) hmix.1 hmix.2 sd st dx dx' ty ty' hd ht cut
    · exact h3 n m e d t x y S T hx hy he hsm.1 hsm.2.1 (by omega) (by omega) hmix sd st dx dx' ty ty' hd ht cut

private def two (u i : Fin n) := if i = u then 2 else 0

private theorem cap (u : Fin n) (v : Fin m) : Frame 1 (two u) (two v) u v u v := by
  refine ⟨fun _ _ => u, fun _ _ => v, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨0, false, false, rfl, rfl⟩, ⟨0, false, false, rfl, rfl⟩⟩
  · intro i
    by_cases h : i = u
    · subst i; simp [two]
    simp [two, h, Ne.symm h]
  · intro j
    by_cases h : j = v
    · subst j; simp [two]
    simp [two, h, Ne.symm h]
  · intro i j
    by_cases h : u = i
    · subst i; by_cases k : v = j <;> simp [k, Nat.even_iff]
    simp [h]
  · intros; rfl
  · intros; rfl
  · intros; rfl

private theorem recover (d : Fin n → ℕ) (x u : Fin n) (hu : 3 ≤ d u) :
    (fun i => two u i + remDeg d (univ.erase x) x u i) = d := by
  funext i
  have p : i ∈ univ.erase x ∨ i = x := by
    by_cases h : i = x <;> simp [h]
  by_cases h : i = u
  · subst i
    simp only [two, remDeg, p, if_true]
    omega
  simp only [two, remDeg, p, if_true, if_neg h, Nat.sub_zero, zero_add]

end

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 n m e d t x y _ _ sd st he _ _ hx hy hy' md mt _ _ _ h3v h3f _ _
  have hn : 0 < n := Fin.pos x
  have hm : 0 < m := Fin.pos y
  have dx : 2 ≤ d x := by rcases hx with h | ⟨h, _⟩ <;> omega
  have dx' : d x ≤ 3 := by rcases hx with h | ⟨h, _⟩ <;> omega
  have hd : ∀ i, i ≠ x → 3 ≤ d i ∧ d i ≤ 10 := fun i hi => ⟨h3v i hi, md i⟩
  have ht : ∀ j, j ≠ y → 3 ≤ t j ∧ t j ≤ 10 := fun j hj => ⟨h3f j hj, mt j⟩
  subst e
  obtain ⟨u, v, hu, hv, L⟩ := grow h1 h2 h3 d t x y dx dx' hy hy' (n + m)
    (univ.erase x) (univ.erase y) (notMem_erase _ _) (notMem_erase _ _)
    (by simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    ((add_sum_erase _ d (mem_univ x)).trans sd)
    ((add_sum_erase _ t (mem_univ y)).trans st)
    (by simpa using hd) (by simpa using ht)
  have g := joinFrames L (cap u v)
    (fun i h _ => by by_contra he; simp [two, he] at h)
    (fun j h _ => by by_contra he; simp [two, he] at h)
  rw [recover d x u (hd u (mem_erase.mp hu).1).1, recover t y v (ht v (mem_erase.mp hv).1).1,
    Nat.add_comm 1] at g
  obtain ⟨V, F, p, q, a, b, c, l, mk, _⟩ := g
  exact ⟨V, F, p, q, a, b, c, l, mk⟩

end OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1_H2_R1
