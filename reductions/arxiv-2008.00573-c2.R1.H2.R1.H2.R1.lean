import OMAReductions.R_arxiv_2008_00573_c2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m + 1 = e →
    3 ≤ n → 3 ≤ m → (d x = 2 ∨ d x = 3 ∧ t y ≤ 5) → 3 ≤ t y → t y ≤ 5 →
    (∀ i, d i ≤ 10) → (∀ j, t j ≤ 10) → (∃ i, 4 ≤ d i) → (∃ j, 4 ≤ t j) →
    ((∃ i, i ≠ x ∧ d i ≤ 6) ∨ ∃ j, j ≠ y ∧ t j ≤ 6) →
    ((∃ i, i ≠ x ∧ d i ≤ 2) ∨ ∃ j, j ≠ y ∧ t j ≤ 2) →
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
      ∃ k b c, V k b = x ∧ F k c = y

def H2 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m),
    (∀ i, 0 < d i) → (∀ j, 0 < t j) → ∑ i, d i = 2 * e → ∑ j, t j = 2 * e → n + m + 1 = e →
    3 ≤ n → 3 ≤ m → (d x = 2 ∨ d x = 3 ∧ t y ≤ 5) → 3 ≤ t y → t y ≤ 5 →
    (∀ i, d i ≤ 10) → (∀ j, t j ≤ 10) → (∃ i, 4 ≤ d i) → (∃ j, 4 ≤ t j) →
    ((∃ i, i ≠ x ∧ d i ≤ 6) ∨ ∃ j, j ≠ y ∧ t j ≤ 6) →
    (∀ i, i ≠ x → 3 ≤ d i) → (∀ j, j ≠ y → 3 ≤ t j) →
    ((∃ i, i ≠ x ∧ d i = 3) ∨ ∃ j, j ≠ y ∧ t j = 3) →
    ((∃ i, 7 ≤ d i) ∨ ∃ j, 7 ≤ t j) →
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
      ∃ k b c, V k b = x ∧ F k c = y

def H3 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T →
    e = S.card + T.card + 2 → 4 < e →
    d x + ∑ i ∈ S, d i = 2 * (e+1) → t y + ∑ j ∈ T, t j = 2 * (e+1) →
    2 ≤ d x → d x ≤ 3 → 3 ≤ t y → t y ≤ 5 →
    (∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) → (∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10) →
    ((∀ i ∈ S, d i ≤ 6) ∧ (∀ j ∈ T, t j ≤ 6) ∨
     (∀ i ∈ S, 4 ≤ d i) ∧ (∀ j ∈ T, 4 ≤ t j)) →
    ¬ (∃ A ⊆ S, ∃ B ⊆ T, (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧
    (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧
    (let p := ∑ i ∈ A, 31 ^ (d i - 3)
     let q := ∑ j ∈ B, 31 ^ (t j - 3)
     (min p q, max p q) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)])) →
    ∃ u v, u ∈ S ∧ v ∈ T ∧
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0)) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T ∨ j = y then t j - (if j = v then 2 else 0) else 0)) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

def H4 : Prop :=
  ∀ (n m e : ℕ) (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (S : Finset (Fin n)) (T : Finset (Fin m)), x ∉ S → y ∉ T →
    e = S.card + T.card → 2 < e →
    (∀ i ∈ S, 3 ≤ d i) → (∀ j ∈ T, 3 ≤ t j) →
    (∑ i ∈ S, d i) = 2 * (S.card + T.card) ∧
    (∑ j ∈ T, t j) = 2 * (S.card + T.card) ∧
    (let p := ∑ i ∈ S, 31 ^ (d i - 3)
     let q := ∑ j ∈ T, 31 ^ (t j - 3)
     (min p q, max p q) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)]) →
    ∃ u v, u ∈ S ∧ v ∈ T ∧
    ∃ (V : Fin e → Bool → Fin n) (F : Fin e → Bool → Fin m),
      (∀ i, (univ.filter fun s : Fin e × Bool => V s.1 s.2 = i).card = (if i ∈ S then d i - (if i = u then 2 else 0) else (if i = x then 2 else 0))) ∧
      (∀ j, (univ.filter fun s : Fin e × Bool => F s.1 s.2 = j).card = (if j ∈ T then t j - (if j = v then 2 else 0) else (if j = y then 2 else 0))) ∧
      (∀ i j, Even (univ.filter fun s : Fin e × Bool × Bool =>
        V s.1 s.2.1 = i ∧ F s.1 s.2.2 = j).card) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k b, g (V k b) (F k false) = g (V k b) (F k true)) →
        ∀ k b c k' b' c', V k b = V k' b' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ g : Fin n → Fin m → Bool, (∀ k c, g (V k false) (F k c) = g (V k true) (F k c)) →
        ∀ k b c k' b' c', F k c = F k' c' → g (V k b) (F k c) = g (V k' b') (F k' c')) ∧
      (∀ (a : Fin n → Bool) (b : Fin m → Bool), (∀ k p q, a (V k p) = b (F k q)) →
        ∀ k k', a (V k false) = a (V k' false)) ∧
      (∃ k b c, V k b = x ∧ F k c = y) ∧ ∃ k b c, V k b = u ∧ F k c = v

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
  exact card_pos.mpr ⟨(k,b), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

-- The sum construction of glue_designs, with a common ambient label set
-- and a corner retained from each summand.
private theorem joinFrames {e e' : ℕ} {d a : Fin n → ℕ} {t f : Fin m → ℕ}
    {x u w : Fin n} {y v z : Fin m}
    (L : Frame e d t x y u v) (R : Frame e' a f u v w z)
    (disV : ∀ i, 0 < a i → 0 < d i → i = u)
    (disF : ∀ j, 0 < f j → 0 < t j → j = v) :
    Frame (e' + e) (fun i => a i + d i) (fun j => f j + t j) x y w z := by
  obtain ⟨A,B,ca,cb,ev,lv,lf,lc,cor,tail⟩ := R
  obtain ⟨V,F,cv,cf,ev',lv',lf',lc',mark,cor'⟩ := L
  have dv : ∀ k b k' b', A k b = V k' b' → A k b = u :=
    fun k b k' b' h => disV _ (present ca k b) (h.symm ▸ present cv k' b')
  have df : ∀ k c k' c', B k c = F k' c' → B k c = v :=
    fun k c k' c' h => disF _ (present cb k c) (h.symm ▸ present cf k' c')
  let V' : Fin (e' + e) → Bool → Fin n := fun k x =>
    Fin.addCases (motive := fun _ => Fin n) (fun k => A k x) (fun k => V k x) k
  let F' : Fin (e' + e) → Bool → Fin m := fun k x =>
    Fin.addCases (motive := fun _ => Fin m) (fun k => B k x) (fun k => F k x) k
  have V1 : ∀ k b, V' (Fin.castAdd e k) b = A k b := by intro k x; simp [V']
  have V2 : ∀ k b, V' (Fin.natAdd e' k) b = V k b := by intro k x; simp [V']
  have F1 : ∀ k b, F' (Fin.castAdd e k) b = B k b := by intro k x; simp [F']
  have F2 : ∀ k b, F' (Fin.natAdd e' k) b = F k b := by intro k x; simp [F']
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
    have e1 : (univ.filter fun x : Fin (e' + e) × Bool × Bool =>
        V' x.1 x.2.1 = i ∧ F' x.1 x.2.2 = j).card =
        (univ.filter fun x : Fin e' × Bool × Bool =>
          A x.1 x.2.1 = i ∧ B x.1 x.2.2 = j).card +
        (univ.filter fun x : Fin e × Bool × Bool =>
          V x.1 x.2.1 = i ∧ F x.1 x.2.2 = j).card := by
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
    have p1 := lf g (fun k b => by
      have := hg (Fin.castAdd e k) b; simpa only [V1, F1] using this)
    have p2 := lf' g (fun k b => by
      have := hg (Fin.natAdd e' k) b; simpa only [V2, F2] using this)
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
    have h1 : ∀ k x y, a (A k x) = b (B k y) := fun k x y => by
      have := h (Fin.castAdd e k) x y; simpa only [V1, F1] using this
    have h2 : ∀ k x y, a (V k x) = b (F k y) := fun k x y => by
      have := h (Fin.natAdd e' k) x y; simpa only [V2, F2] using this
    have p1 := lc a b h1
    have p2 := lc' a b h2
    have cross : ∀ k k', a (A k false) = a (V k' false) := by
      intro k k'
      have q1 : a (A k1 false) = a (u) := by
        rw [h1 k1 false c1, ← h1 k1 b1 c1, hA]
      have q2 : a (V k2 false) = a (u) := by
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

  · obtain ⟨k,b,c,h,l⟩ := mark
    exact ⟨Fin.natAdd e' k,b,c,(V2 k b).trans h,(F2 k c).trans l⟩
  · obtain ⟨k,b,c,h,l⟩ := tail
    exact ⟨Fin.castAdd e k,b,c,(V1 k b).trans h,(F1 k c).trans l⟩

private def remDeg (d : Fin n → ℕ) (S : Finset (Fin n)) (x u i : Fin n) :=
  if i ∈ S ∨ i = x then d i - (if i = u then 2 else 0) else 0

private def partDeg (d : Fin n → ℕ) (A : Finset (Fin n)) (u w i : Fin n) :=
  if i ∈ A then d i - (if i = w then 2 else 0) else (if i = u then 2 else 0)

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

private theorem separate {d : Fin n → ℕ} {S A : Finset (Fin n)} {x u w : Fin n}
    (hx : x ∉ S) (ha : A ⊆ S) :
    ∀ i, 0 < partDeg d A u w i → 0 < remDeg d (S \ A) x u i → i = u := by
  intro i h k
  by_cases hi : i ∈ A
  · have ix : i ≠ x := fun h => hx (h ▸ ha hi)
    simp [remDeg, hi, ix] at k
  by_contra ne
  simp [partDeg, hi, ne] at h

-- Base 31 records the multiplicities of degrees 3, 4, 5, 6.
-- The order of the two entries is immaterial.
private def Cut (d : Fin n → ℕ) (t : Fin m → ℕ) (A : Finset (Fin n)) (B : Finset (Fin m)) : Prop :=
    (∑ i ∈ A, d i) = 2 * (A.card + B.card) ∧
    (∑ j ∈ B, t j) = 2 * (A.card + B.card) ∧
    (let p := ∑ i ∈ A, 31 ^ (d i - 3)
     let q := ∑ j ∈ B, 31 ^ (t j - 3)
     (min p q, max p q) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)])


-- Two parallel rectangles connect every occupied cell in both directions.
-- Extra edges with a repeated end or side preserve parity.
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


private theorem small {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {S : Finset (Fin n)} {T : Finset (Fin m)} {e : ℕ}
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (hx : x ∉ S) (hy : y ∉ T) (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e+1)) (st : t y + ∑ j ∈ T, t j = 2 * (e+1))
    (le : e ≤ 4) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  have a : 0 < S.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at sd
    omega
  have b : 0 < T.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at st
    omega
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show T.card = 1 by omega)
  have ee : e = 4 := by omega
  clear he
  subst e
  simp only [mem_singleton] at hx hy
  rw [sum_singleton] at sd st
  refine ⟨u,v,mem_singleton_self _,mem_singleton_self _,box hx hy (fourTests _ _ dx dx' ty ty') ?_ ?_⟩
  · intro i
    by_cases h : i = x
    · subst i; simp [remDeg,hx]
    by_cases g : i = u
    · subst i
      simp [remDeg,h]
      omega
    simp [remDeg,h,g]
  · intro i
    by_cases h : i = y
    · subst i; simp [remDeg,hy]
    by_cases g : i = v
    · subst i
      simp [remDeg,h]
      omega
    simp [remDeg,h,g]

private theorem unitBlock {d : Fin n → ℕ} {t : Fin m → ℕ} {x : Fin n} {y : Fin m}
    {A : Finset (Fin n)} {B : Finset (Fin m)}
    (hx : x ∉ A) (hy : y ∉ B) (hc : Cut d t A B) (le : A.card + B.card ≤ 2) :
    ∃ u v, u ∈ A ∧ v ∈ B ∧
      Frame (A.card + B.card) (partDeg d A x u) (partDeg t B y v) x y u v := by
  obtain ⟨sd,st,code⟩ := hc
  have pos : 0 < A.card + B.card := by
    by_contra! he
    have ha := card_eq_zero.mp (show A.card = 0 by omega)
    have hb := card_eq_zero.mp (show B.card = 0 by omega)
    subst A B
    simp only [sum_empty] at code
    exact (by decide +kernel : ¬ (min (0 : ℕ) 0, max (0 : ℕ) 0) ∈ [(2,29791),(31,31),(33,1922),(124,1924),(186,59586),(962,962),(1086,59586),(1926,2015),(1928,3906),(1930,5797),(1932,7688),(1986,59586),(2046,30757),(2077,59588),(2977,59588),(3937,30759),(3968,59590),(4868,59590),(5768,59590),(5828,30761),(7719,30763),(7750,59594),(11532,59598)]) code
  have a : 0 < A.card := by
    by_contra! h
    have k := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    rw [k, sum_empty] at sd
    simp only [card_empty] at sd
    omega
  have b : 0 < B.card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h), sum_empty] at st
    simp only [card_empty] at st
    omega
  obtain ⟨u,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  obtain ⟨v,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  simp only [mem_singleton] at hx hy
  simp only [card_singleton, sum_singleton] at sd st ⊢
  refine ⟨u,v,mem_singleton_self _,mem_singleton_self _,box hx hy square ?_ ?_⟩
  · intro i
    by_cases h : i = u
    · subst i; simp [partDeg,Ne.symm hx,sd]
    simp [partDeg,h]
  · intro j
    by_cases h : j = v
    · subst j; simp [partDeg,Ne.symm hy,st]
    simp [partDeg,h]

private theorem grow (base : H3) (block : H4)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (e : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) (hx : x ∉ S) (hy : y ∉ T)
    (he : e = S.card + T.card + 2)
    (sd : d x + ∑ i ∈ S, d i = 2 * (e+1)) (st : t y + ∑ j ∈ T, t j = 2 * (e+1))
    (hd : ∀ i ∈ S, 3 ≤ d i ∧ d i ≤ 10) (ht : ∀ j ∈ T, 3 ≤ t j ∧ t j ≤ 10)
    (ran : (∀ i ∈ S, d i ≤ 6) ∧ (∀ j ∈ T, t j ≤ 6) ∨
     (∀ i ∈ S, 4 ≤ d i) ∧ (∀ j ∈ T, 4 ≤ t j)) :
    ∃ u v, u ∈ S ∧ v ∈ T ∧ Frame e (remDeg d S x u) (remDeg t T y v) x y u v := by
  induction e using Nat.strong_induction_on generalizing S T with
  | _ e ih =>
    by_cases cut : ∃ A ⊆ S, ∃ B ⊆ T, Cut d t A B
    · obtain ⟨A,ha,B,hb,hc⟩ := cut
      have xa : x ∉ A := fun h => hx (ha h)
      have yb : y ∉ B := fun h => hy (hb h)
      have make (u v) (hu : u ∉ A) (hv : v ∉ B) :
          ∃ w z, w ∈ A ∧ z ∈ B ∧
          Frame (A.card+B.card) (partDeg d A u w) (partDeg t B v z) u v w z := by
        by_cases h : A.card+B.card ≤ 2
        · exact unitBlock hu hv hc h
        exact block n m _ d t u v A B hu hv rfl (by omega) (fun i hi => (hd i (ha hi)).1)
          (fun j hj => (ht j (hb hj)).1) hc
      have pos : 0 < A.card + B.card := by
        obtain ⟨w,_,hw,_⟩ := make x y xa yb
        have : 0 < A.card := card_pos.mpr ⟨w,hw⟩
        omega
      have sa := card_le_card ha
      have sb := card_le_card hb
      have ca := card_sdiff_of_subset ha
      have cb := card_sdiff_of_subset hb
      have da := sum_sdiff (f := d) ha
      have db := sum_sdiff (f := t) hb
      have hda := And.left hc
      have hdb := And.left (And.right hc)
      have sub : ∀ i ∈ S \ A, i ∈ S := fun _ h => (mem_sdiff.mp h).1
      have sub' : ∀ j ∈ T \ B, j ∈ T := fun _ h => (mem_sdiff.mp h).1
      obtain ⟨u,v,hu,hv,L⟩ := ih (e - (A.card + B.card)) (by omega) (S \ A) (T \ B)
        (fun h => hx (sub x h)) (fun h => hy (sub' y h)) (by omega) (by omega) (by omega)
        (fun i hi => hd i (sub i hi)) (fun j hj => ht j (sub' j hj))
        (ran.imp (fun h => ⟨fun i hi => h.1 i (sub i hi),fun j hj => h.2 j (sub' j hj)⟩)
          (fun h => ⟨fun i hi => h.1 i (sub i hi),fun j hj => h.2 j (sub' j hj)⟩))
      obtain ⟨w,z,hw,hz,R⟩ := make u v (mem_sdiff.mp hu).2 (mem_sdiff.mp hv).2
      have p : Frame (A.card+B.card) (partDeg d A u w) (partDeg t B v z) u v w z := R
      have g := joinFrames L p (separate hx ha) (separate hy hb)
      rw [restore hx ha hu hw hd, restore hy hb hv hz ht,
        show A.card+B.card+(e-(A.card+B.card)) = e by omega] at g
      exact ⟨w,z,ha hw,hb hz,g⟩
    by_cases h : e ≤ 4
    · exact small dx dx' ty ty' hx hy he sd st h
    exact base n m e d t x y S T hx hy he (by omega) sd st dx dx' ty ty' hd ht ran cut

private def two (u i : Fin n) := if i = u then 2 else 0

private theorem cap (u : Fin n) (v : Fin m) : Frame 1 (two u) (two v) u v u v := by
  refine ⟨fun _ _ => u, fun _ _ => v, ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨0,false,false,rfl,rfl⟩, ⟨0,false,false,rfl,rfl⟩⟩
  · intro i
    by_cases h : i = u
    · subst i; simp [two]
    simp [two,h,Ne.symm h]
  · intro j
    by_cases h : j = v
    · subst j; simp [two]
    simp [two,h,Ne.symm h]
  · intro i j
    by_cases h : u = i
    · subst i; by_cases k : v = j <;> simp [k,Nat.even_iff]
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

private theorem finish (base : H3) (block : H4)
    (d : Fin n → ℕ) (t : Fin m → ℕ) (x : Fin n) (y : Fin m)
    (sd : ∑ i, d i = 2 * (n+m+1)) (st : ∑ j, t j = 2 * (n+m+1))
    (dx : 2 ≤ d x) (dx' : d x ≤ 3) (ty : 3 ≤ t y) (ty' : t y ≤ 5)
    (hd : ∀ i, i ≠ x → 3 ≤ d i ∧ d i ≤ 10) (ht : ∀ j, j ≠ y → 3 ≤ t j ∧ t j ≤ 10)
    (ran : (∀ i, i ≠ x → d i ≤ 6) ∧ (∀ j, j ≠ y → t j ≤ 6) ∨
     (∀ i, i ≠ x → 4 ≤ d i) ∧ (∀ j, j ≠ y → 4 ≤ t j)) :
    ∃ u v, Frame (n+m+1) d t x y u v := by
  have hn : 0 < n := Fin.pos x
  have hm : 0 < m := Fin.pos y
  obtain ⟨u,v,hu,hv,L⟩ := grow base block d t x y dx dx' ty ty' (n+m)
    (univ.erase x) (univ.erase y) (notMem_erase _ _) (notMem_erase _ _)
    (by simp only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega) ((add_sum_erase _ d (mem_univ x)).trans sd)
    ((add_sum_erase _ t (mem_univ y)).trans st)
    (by simpa using hd) (by simpa using ht) (by simpa using ran)
  have g := joinFrames L (cap u v)
    (fun i h _ => by by_contra he; simp [two,he] at h)
    (fun j h _ => by by_contra he; simp [two,he] at h)
  rw [recover d x u (hd u (mem_erase.mp hu).1).1, recover t y v (ht v (mem_erase.mp hv).1).1,
    Nat.add_comm 1] at g
  exact ⟨u,v,g⟩

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2008_00573_c2_R1_H2_R1.H2 := by
  intro low mixed base block n m e d t x y pd pt sd st he hn hm hx hy hy' md mt hd ht hs
  by_cases h : (∃ i, i ≠ x ∧ d i ≤ 2) ∨ ∃ j, j ≠ y ∧ t j ≤ 2
  · exact low n m e d t x y pd pt sd st he hn hm hx hy hy' md mt hd ht hs h
  push Not at h
  by_cases rr : ((∃ i, i ≠ x ∧ d i = 3) ∨ ∃ j, j ≠ y ∧ t j = 3) ∧
      ((∃ i, 7 ≤ d i) ∨ ∃ j, 7 ≤ t j)
  · exact mixed n m e d t x y pd pt sd st he hn hm hx hy hy' md mt hd ht hs (fun i hi => h.1 i hi) (fun j hj => h.2 j hj) rr.1 rr.2
  have ran : ((∀ i, i ≠ x → d i ≤ 6) ∧ (∀ j, j ≠ y → t j ≤ 6)) ∨
      (∀ i, i ≠ x → 4 ≤ d i) ∧ (∀ j, j ≠ y → 4 ≤ t j) := by
    by_cases r : (∃ i, 7 ≤ d i) ∨ ∃ j, 7 ≤ t j
    · by_cases c : (∃ i, i ≠ x ∧ d i = 3) ∨ ∃ j, j ≠ y ∧ t j = 3
      · exact False.elim (rr ⟨c,r⟩)
      push Not at c
      exact .inr ⟨fun i hi => by have := h.1 i hi; have := c.1 i hi; omega,
        fun j hj => by have := h.2 j hj; have := c.2 j hj; omega⟩
    push Not at r
    exact .inl ⟨fun i _ => Nat.le_of_lt_succ (r.1 i), fun j _ => Nat.le_of_lt_succ (r.2 j)⟩
  subst e
  obtain ⟨_,_,V,F,p,q,a,b,c,l,mk,_⟩ := finish base block d t x y sd st (by omega) (by omega) hy hy'
    (fun i hi => ⟨h.1 i hi, md i⟩) (fun j hj => ⟨h.2 j hj, mt j⟩) ran
  exact ⟨V,F,p,q,a,b,c,l,mk⟩

end OMA.R_arxiv_2008_00573_c2_R1_H2_R1_H2_R1
