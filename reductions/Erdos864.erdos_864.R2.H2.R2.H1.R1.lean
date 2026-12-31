import OMAReductions.R_Erdos864_erdos_864_R2_H2_R2

-- Reduction Erdos864.erdos_864.R2.H2.R2.H1.R1 of step Erdos864.erdos_864.R2.H2.R2.H1
-- Credit: @MonMothma1ABY

/-!
Positive lags at the lower quantile of a Sidon set

Write b for the size of B, q = 32k and A for its first approximately b/q elements.
A lag d counts ordered pairs x,y in A for which x+y+z+d lies in B.
At lag zero the count vanishes. The two hypotheses concern positive lags.
The third summand z belongs to A in H1 and to its complement in H2.
For the latter, both endpoints of the difference belong to the complement.

Each hypothesis asks for just one suitable difference among a fixed number
of offsets. The range of those offsets is fixed before the size limit.
Two finite Ramsey arguments give ordered blocks P,Q with every cross pair
suitable for both counts. Translate the reflected prefix by P and the direct
prefix by Q. Sidon uniqueness gives enough distinct shifts even after collisions.
A two-window second moment then controls the trimmed set with the required
constant. A single window first disposes of the case of low internal overlap.

The sliding-window method and the endpoint lemma inside come from the parent
reduction by @MonMothma1ABY. The other incidence estimates below allow two
different finite sets of shifts.
-/

namespace OMA.R_Erdos864_erdos_864_R2_H2_R2_H1_R1

open Finset
open OMA.R_Erdos864_erdos_864_R2_H2_R2 (inside)

/-- Near triples with all three terms in the prefix. -/
def H1 : Prop :=
  let Sid (B : Finset ℕ) : Prop :=
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x < y → x + w = y + z → x = z
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i ≠ j ∧ ((B ×ˢ B).filter (fun p => p.1 + i = p.2 + j)).Nonempty then 1 else 0
  let edges (B U V : Finset ℕ) := ∑ i ∈ U, ∑ j ∈ V, seen B i j
  let lag (B A Z : Finset ℕ) (d : ℕ) : ℕ :=
    ∑ x ∈ A, ∑ y ∈ A, if ∃ z ∈ Z, x+y+z+d ∈ B then 1 else 0
  ∀ k : ℕ, 0 < k → ∃ r : ℕ, ∀ M : ℕ, ∃ n₀ : ℕ, ∀ (B : Finset ℕ) (a : ℕ),
  let q := 32*k
  let b := B.card
  let A := B.filter (fun x => x ≤ a)
  n₀ ≤ b → (∀ x ∈ B, 0 < x) → Sid B →
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B) →
  b ≤ q*A.card → (q-1)*b ≤ q*(B.filter (fun x => a ≤ x)).card →
  (∀ U ⊆ range (b^2/q), q*b ≤ U.card → 2*U.card^2 < 3*edges B U U) →
  ∀ S ⊆ range M, r ≤ S.card →
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ 8*q^3*lag B A A (j-i) ≤ b^2

/-- Near triples with the third term and the output in the upper part. -/
def H2 : Prop :=
  let Sid (B : Finset ℕ) : Prop :=
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x < y → x + w = y + z → x = z
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i ≠ j ∧ ((B ×ˢ B).filter (fun p => p.1 + i = p.2 + j)).Nonempty then 1 else 0
  let edges (B U V : Finset ℕ) := ∑ i ∈ U, ∑ j ∈ V, seen B i j
  let lag (B A Z : Finset ℕ) (d : ℕ) : ℕ :=
    ∑ x ∈ A, ∑ y ∈ A, if ∃ z ∈ Z, x+y+z+d ∈ B then 1 else 0
  ∀ k : ℕ, 0 < k → ∃ r : ℕ, ∀ M : ℕ, ∃ n₀ : ℕ, ∀ (B : Finset ℕ) (a : ℕ),
  let q := 32*k
  let b := B.card
  let A := B.filter (fun x => x ≤ a)
  n₀ ≤ b → (∀ x ∈ B, 0 < x) → Sid B →
  (∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B) →
  b ≤ q*A.card → (q-1)*b ≤ q*(B.filter (fun x => a ≤ x)).card →
  (∀ U ⊆ range (b^2/q), q*b ≤ U.card → 2*U.card^2 < 3*edges B U U) →
  ∀ S ⊆ range M, r ≤ S.card →
    ∃ i ∈ S, ∃ j ∈ S, i < j ∧ 8*q^3*lag B A (B \ A) (j-i) ≤ b^2

-- Finite two-color selection with an explicit size threshold.
lemma ramsey (R : ℕ → ℕ → Prop) (u v : ℕ) (S : Finset ℕ) (hs : 2^(u+v) ≤ S.card) :
    (∃ T ⊆ S, u ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → R i j) ∨
    (∃ T ⊆ S, v ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → ¬R i j) := by
  classical
  induction u generalizing v S with
  | zero =>
    left
    exact ⟨∅, empty_subset _, by simp, by simp⟩
  | succ u ihu =>
    induction v generalizing S with
    | zero =>
      right
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ v ihv =>
      have hn : S.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) hs)
      let a := S.min' hn
      have ha : a ∈ S := min'_mem S hn
      let T := S.erase a
      let Y := T.filter (R a)
      let N := T.filter (fun j => ¬R a j)
      have hy : Y ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hn' : N ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hmin (i : ℕ) (hi : i ∈ S) : a ≤ i := min'_le S i hi
      have split : Y.card + N.card + 1 = S.card := by
        unfold Y N T
        rw [card_filter_add_card_filter_not, card_erase_add_one ha]
      by_cases h : 2^(u+v.succ) ≤ Y.card
      · rcases ihu v.succ Y h with ⟨W,hw,hwc,hR⟩ | ⟨W,hw,hwc,hR⟩
        · left
          have hd : a ∉ W := fun hw' => (mem_erase.mp (mem_filter.mp (hw hw')).1).1 rfl
          refine ⟨insert a W, insert_subset ha (hw.trans hy), ?_, ?_⟩
          · rw [card_insert_of_notMem hd]
            omega
          · intro i hi j hj hij
            rcases mem_insert.mp hj with rfl|hj
            · exact False.elim (hij.not_ge (hmin i ((insert_subset ha (hw.trans hy)) hi)))
            rcases mem_insert.mp hi with rfl|hi
            · exact (mem_filter.mp (hw hj)).2
            · exact hR i hi j hj hij
        · exact Or.inr ⟨W,hw.trans hy,hwc,hR⟩
      · have hncard : 2^(u.succ+v) ≤ N.card := by
          rw [show u.succ+v.succ = (u+v.succ)+1 by omega,pow_succ] at hs
          rw [show u.succ+v = u+v.succ by omega]
          omega
        rcases ihv N hncard with ⟨W,hw,hwc,hR⟩ | ⟨W,hw,hwc,hR⟩
        · exact Or.inl ⟨W,hw.trans hn',hwc,hR⟩
        · right
          have hd : a ∉ W := fun hw' => (mem_erase.mp (mem_filter.mp (hw hw')).1).1 rfl
          refine ⟨insert a W, insert_subset ha (hw.trans hn'), ?_, ?_⟩
          · rw [card_insert_of_notMem hd]
            omega
          · intro i hi j hj hij
            rcases mem_insert.mp hj with rfl|hj
            · exact False.elim (hij.not_ge (hmin i ((insert_subset ha (hw.trans hn')) hi)))
            rcases mem_insert.mp hi with rfl|hi
            · exact (mem_filter.mp (hw hj)).2
            · exact hR i hi j hj hij

-- Take a first block and a last block in the natural order.
lemma cut_ordered (m n : ℕ) (S : Finset ℕ) (h : m+n ≤ S.card) :
    ∃ P ⊆ S, ∃ Q ⊆ S, P.card = m ∧ Q.card = n ∧ ∀ i ∈ P, ∀ j ∈ Q, i < j := by
  induction m generalizing S with
  | zero =>
    obtain ⟨Q,hq,hc⟩ := exists_subset_card_eq (by omega : n ≤ S.card)
    exact ⟨∅,empty_subset _,Q,hq,by simp,hc,by simp⟩
  | succ m ih =>
    have hn : S.Nonempty := card_pos.mp (by omega)
    let a := S.min' hn
    have ha : a ∈ S := min'_mem S hn
    have hcard := card_erase_add_one ha
    obtain ⟨P,hp,Q,hq,hpc,hqc,hlt⟩ := ih (S.erase a) (by omega)
    have hd : a ∉ P := fun h' => (mem_erase.mp (hp h')).1 rfl
    refine ⟨insert a P,insert_subset ha (hp.trans (erase_subset _ _)),
      Q,hq.trans (erase_subset _ _),by rw [card_insert_of_notMem hd,hpc],hqc,?_⟩
    intro i hi j hj
    rcases mem_insert.mp hi with rfl | hi
    · have hj' := mem_erase.mp (hq hj)
      exact lt_of_le_of_ne (min'_le S j hj'.2) hj'.1.symm
    · exact hlt i hi j hj

-- Choose the offsets for both counts and sum their costs.
lemma collect {q r s M b : ℕ} (hq : 0 < q)
    (hM : 2^(2^(2*q^2+2*q^2+s)+r) ≤ M)
    (f g : ℕ → ℕ)
    (hf : ∀ S ⊆ range M, r ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i < j ∧ 8*q^3*f (j-i) ≤ b^2)
    (hg : ∀ S ⊆ range M, s ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i < j ∧ 8*q^3*g (j-i) ≤ b^2) :
    ∃ P ⊆ range M, ∃ Q ⊆ range M, P.card = 2*q^2 ∧ Q.card = 2*q^2 ∧
      (∀ i ∈ P, ∀ j ∈ Q, i < j) ∧
      (∑ i ∈ P, ∑ j ∈ Q, (f (j-i)+g (j-i))) ≤ q*b^2 := by
  have extract (F : ℕ → ℕ) (t u : ℕ)
      (hF : ∀ S ⊆ range M, u ≤ S.card → ∃ i ∈ S, ∃ j ∈ S, i < j ∧ 8*q^3*F (j-i) ≤ b^2)
      (S : Finset ℕ) (hs : S ⊆ range M) (h : 2^(t+u) ≤ S.card) :
      ∃ T ⊆ S, t ≤ T.card ∧ ∀ i ∈ T, ∀ j ∈ T, i < j → 8*q^3*F (j-i) ≤ b^2 := by
    rcases ramsey (fun i j => 8*q^3*F (j-i) ≤ b^2) t u S h with yes | ⟨T,ht,htc,hno⟩
    · exact yes
    obtain ⟨i,hi,j,hj,hl,he⟩ := hF T (ht.trans hs) htc
    exact False.elim (hno i hi j hj hl he)
  obtain ⟨T,ht,htc,h₁⟩ := extract f (2^(2*q^2+2*q^2+s)) r hf (range M) (Subset.refl _)
    (by rw [card_range]; exact hM)
  obtain ⟨W,hw,hwc,h₂⟩ := extract g (2*q^2+2*q^2) s hg T ht htc
  obtain ⟨P,hp,Q,hQ,hpc,hqc,ho⟩ := cut_ordered (2*q^2) (2*q^2) W hwc
  refine ⟨P,hp.trans (hw.trans ht),Q,hQ.trans (hw.trans ht),hpc,hqc,ho,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*q^3 by positivity)
  calc
    _ = ∑ i ∈ P, ∑ j ∈ Q, 8*q^3 * (f (j-i)+g (j-i)) := by simp only [mul_sum]
    _ ≤ ∑ _i ∈ P, ∑ _j ∈ Q, (b^2 + b^2) := by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      have hl := ho i hi j hj
      rw [mul_add]
      exact Nat.add_le_add (h₁ i (hw (hp hi)) j (hw (hQ hj)) hl)
        (h₂ i (hp hi) j (hQ hj) hl)
    _ = _ := by rw [sum_const, sum_const,smul_eq_mul,smul_eq_mul,hpc,hqc]; ring

-- Clear the scale factors without rounding the leading constant.
set_option maxHeartbeats 600000 in
lemma numeric {b v m e R L q k : ℕ} (hk : 0 < k) (hq : q = 32*k)
    (hm : 0 < m) (hsize : q*b ≤ m) (htrim : (q-1)*b ≤ q*v)
    (hsupp : 3*q*R ≤ 4*q*L + 3*b^2)
    (hdrop : q*e ≤ m^2)
    (hbound : 2*(m*v)^2 ≤ R*(m*(2*b+m)+e)) :
    6*k*b^2 ≤ (4*k+1)*L := by
  have hqpos : 0 < q := by omega
  have h₁ : q*(m*(2*b+m)+e) ≤ (q+3)*m^2 := by
    nlinarith only [Nat.mul_le_mul_left m hsize,hdrop]
  have h₂ := Nat.mul_le_mul hsupp h₁
  have h₃ := Nat.mul_le_mul_left (3*q^2) hbound
  have h₄ : 6*(q*v)^2 ≤ (4*q*L+3*b^2)*(q+3) := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    nlinarith only [h₂,h₃]
  have h₅ : 6*(q*b-b)^2 ≤ (4*q*L+3*b^2)*(q+3) := by
    rw [Nat.sub_mul, one_mul] at htrim
    exact (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left htrim 2)).trans h₄
  have hg : b ≤ q*b := Nat.le_mul_of_pos_left b hqpos
  have hw : q*b-b+b = q*b := Nat.sub_add_cancel hg
  have he : 6*q^2*b^2 ≤ 4*q*(q+3)*L+(15*q+3)*b^2 := by
    nlinarith only [h₅, congrArg (fun z : ℕ => z^2) hw,
      congrArg (fun z : ℕ => b*z) hw]
  have hconst : (15*q+3)*(4*k+1)+24*k*q*(q+3) ≤ (6*q^2)*(4*k+1) := by
    rw [hq]
    nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*q*(q+3) by positivity)
  nlinarith only [Nat.mul_le_mul_right (4*k+1) he, Nat.mul_le_mul_right (b^2) hconst]

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R2_H2_R2.H1 := by
  let Sid (B : Finset ℕ) : Prop :=
    ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, ∀ w ∈ B, x < y → x + w = y + z → x = z
  let mulCount (B : Finset ℕ) (i j : ℕ) :=
    ((B ×ˢ B).filter (fun p => p.1 + i = p.2 + j)).card
  let hit (B : Finset ℕ) (i x : ℕ) : ℕ :=
    ∑ b ∈ B, if b + i = x then 1 else 0
  let window (B U : Finset ℕ) (x : ℕ) := ∑ i ∈ U, hit B i x
  let cross (B U V : Finset ℕ) := ∑ i ∈ U, ∑ j ∈ V, mulCount B i j
  let covers (B U R : Finset ℕ) : Prop := ∀ x ∈ B, ∀ i ∈ U, x + i ∈ R
  let seen (B : Finset ℕ) (i j : ℕ) : ℕ :=
    if i ≠ j ∧ ((B ×ˢ B).filter (fun p => p.1 + i = p.2 + j)).Nonempty then 1 else 0
  let edges (B U V : Finset ℕ) := ∑ i ∈ U, ∑ j ∈ V, seen B i j
  let dispersed (B : Finset ℕ) (k L : ℕ) : Prop :=
    ∀ a d : ℕ, 3*d ≤ 2*L → B.card < 12*k*(B \ Icc a (a+d)).card
  let expandBy (X P : Finset ℕ) := (X ×ˢ P).image (fun p => p.1 + p.2)
  let cost (B X Y : Finset ℕ) (i j : ℕ) :=
    if i = j then (0 : ℕ) else ∑ x ∈ X, ∑ y ∈ Y, seen B (x+i) (y+j)
  let lag (B A Z : Finset ℕ) (d : ℕ) : ℕ :=
    ∑ x ∈ A, ∑ y ∈ A, if ∃ z ∈ Z, x+y+z+d ∈ B then 1 else 0

  -- A nonzero difference occurs at most once.
  have singlePair {B : Finset ℕ} (hs : Sid B) {i j : ℕ} (hne : i ≠ j) :
      mulCount B i j ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨x,y⟩ hp ⟨z,w⟩ hq
    simp only [mem_filter, mem_product] at hp hq
    rcases hp with ⟨⟨hx,hy⟩,he⟩
    rcases hq with ⟨⟨hz,hw⟩,hf⟩
    have h : x = z := by
      rcases lt_or_ge x y with h|h
      · exact hs x hx y hy z hz w hw h (by omega)
      · have := hs y hy x hx w hw z hz (by omega) (by omega)
        omega
    exact Prod.ext h (by dsimp; omega)

  have diagonal (B : Finset ℕ) (i : ℕ) : mulCount B i i ≤ B.card := by
    have h : (B ×ˢ B).filter (fun p => p.1 + i = p.2 + i) ⊆ B.image (fun x => (x,x)) := by
      rintro ⟨x,y⟩ hp
      obtain ⟨hxy, he⟩ := mem_filter.mp hp
      exact mem_image.mpr ⟨x, (mem_product.mp hxy).1, Prod.ext rfl (Nat.add_right_cancel he)⟩
    exact (card_le_card h).trans card_image_le

  have selfCross {B : Finset ℕ} (hs : Sid B) (U : Finset ℕ) :
      cross B U U ≤ U.card * (B.card + U.card) := by
    have h (i : ℕ) (hi : i ∈ U) : ∑ j ∈ U, mulCount B i j ≤ B.card + U.card := by
      have he : ∀ j ∈ U, mulCount B i j ≤ (if i = j then B.card else 0) + 1 := by
        intro j _
        split_ifs with h
        · subst j
          exact (diagonal B i).trans (Nat.le_succ _)
        · simpa using singlePair hs h
      apply (sum_le_sum he).trans
      simp [sum_add_distrib, hi]
    exact (sum_le_sum h).trans (by rw [sum_const, smul_eq_mul])

  have mass {B U R : Finset ℕ} (hc : covers B U R) :
      ∑ x ∈ R, window B U x = U.card * B.card := by
    unfold window
    rw [sum_comm]
    refine (sum_congr rfl (g := fun _ => B.card) ?_).trans ?_
    · intro i hi
      unfold hit
      rw [sum_comm]
      refine (sum_congr rfl (g := fun _ => 1) ?_).trans ?_
      · intro b hb
        rw [sum_ite_eq, if_pos (hc b hb i hi)]
      · simp
    · rw [sum_const, smul_eq_mul]

  have hitDot {B U R : Finset ℕ} (hc : covers B U R) {i : ℕ} (hi : i ∈ U) (j : ℕ) :
      ∑ x ∈ R, hit B i x * hit B j x = mulCount B i j := by
    unfold hit mulCount
    have e (S : Finset (ℕ × ℕ)) (p : ℕ × ℕ → Prop) [DecidablePred p] :
        (S.filter p).card = ∑ z ∈ S, if p z then 1 else 0 := by rw [← sum_filter]; simp
    rw [e, sum_product]
    simp only [sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq, if_pos (hc a ha i hi)]
    simp [eq_comm]

  have winDot {B U R : Finset ℕ} (hc : covers B U R) (V : Finset ℕ) :
      ∑ x ∈ R, window B U x * window B V x = cross B U V := by
    simp only [window, cross, sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => hitDot hc hi j)

  -- Both families contribute mass. Only their mixed inner product remains.
  have twoWindow {B U V R : Finset ℕ} (hs : Sid B)
      (hu : covers B U R) (hv : covers B V R) (he : U.card = V.card) :
      2 * (U.card * B.card)^2 ≤ R.card * (U.card * (B.card + U.card) + cross B U V) := by
    have h := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℕ))
      (fun x => window B U x + window B V x)
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, sum_add_distrib, mass hu, mass hv] at h
    have heq : (∑ x ∈ R, (window B U x + window B V x)^2) =
        cross B U U + 2 * cross B U V + cross B V V := by
      simp_rw [add_sq, sq, mul_assoc]
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, winDot hu, winDot hu, winDot hv]
    rw [heq, ← he] at h
    have b₁ := selfCross hs U
    have b₂ := selfCross hs V
    rw [← he] at b₂
    have hhi := Nat.mul_le_mul_left R.card (Nat.add_le_add
      (Nat.add_le_add b₁ (le_refl (2 * cross B U V))) b₂)
    nlinarith only [h, hhi]

  have oneWindow {B U R : Finset ℕ} (hs : Sid B) (hu : covers B U R) :
      (U.card * B.card)^2 ≤ R.card * (U.card * (B.card + U.card)) := by
    have h := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℕ)) (window B U)
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, mass hu] at h
    have hw : (∑ x ∈ R, window B U x ^ 2) = cross B U U := by
      simp only [sq, winDot hu]
    rw [hw] at h
    exact h.trans (Nat.mul_le_mul_left _ (selfCross hs U))

  have monoSid {B T : Finset ℕ} (hs : Sid B) (ht : T ⊆ B) : Sid T :=
    fun x hx y hy z hz w hw => hs x (ht hx) y (ht hy) z (ht hz) w (ht hw)

  have cross_bound {B T : Finset ℕ} (hs : Sid B) (ht : T ⊆ B) (U V : Finset ℕ) :
      cross T U V ≤ U.card * B.card + edges B U V := by
    have h (i j : ℕ) : mulCount T i j ≤ (if i = j then B.card else 0) + seen B i j := by
      by_cases hij : i = j
      · subst j
        rw [if_pos rfl]
        exact ((diagonal T i).trans (card_le_card ht)).trans (Nat.le_add_right _ _)
      rw [if_neg hij, zero_add]
      by_cases hne : ((T ×ˢ T).filter (fun p => p.1 + i = p.2 + j)).Nonempty
      · obtain ⟨p,hp⟩ := hne
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hx,hy⟩ := mem_product.mp hp
        unfold seen
        rw [if_pos ⟨hij, p, mem_filter.mpr ⟨mem_product.mpr ⟨ht hx,ht hy⟩,he⟩⟩]
        exact singlePair (monoSid hs ht) hij
      · unfold mulCount
        rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
        exact Nat.zero_le _
    have hrow (i : ℕ) : ∑ j ∈ V, mulCount T i j ≤ B.card + ∑ j ∈ V, seen B i j := by
      apply (sum_le_sum (s := V) (fun j _ => h i j)).trans
      rw [sum_add_distrib, sum_ite_eq]
      split <;> omega
    apply (sum_le_sum (s := U) (fun i _ => hrow i)).trans
    rw [sum_add_distrib, sum_const, smul_eq_mul]

  -- Keep the upper tail starting at the first rank reaching a fraction 1/q.
  have cutoff {B : Finset ℕ} {k L q : ℕ} (hq : 12*k ≤ q)
      (hb : B ⊆ Icc 1 L) (hd : dispersed B k L) (hn : 0 < B.card) :
      ∃ a : ℕ, 3*a ≤ L ∧ B.card ≤ q*(B.filter (fun x => x ≤ a)).card ∧
        (q-1)*B.card ≤ q*(B.filter (fun x => a ≤ x)).card := by
    let good (a : ℕ) := B.card ≤ q*(B.filter (fun x => x ≤ a)).card
    let d := 2*L/3
    let u := L-d
    have h₁ := hd u d (by unfold d; omega)
    have h₂ : B \ Icc u (u+d) ⊆ B.filter (fun x => x ≤ L/3) := by
      intro x hx
      obtain ⟨hxb,ho⟩ := mem_sdiff.mp hx
      have hxL := (mem_Icc.mp (hb hxb)).2
      rw [mem_Icc] at ho
      unfold u d at ho
      exact mem_filter.mpr ⟨hxb, by omega⟩
    have hu : good (L/3) := h₁.le.trans (Nat.mul_le_mul hq (card_le_card h₂))
    have hg : ∃ a, good a := ⟨L/3,hu⟩
    let a := Nat.find hg
    have ha : a ≤ L/3 := Nat.find_min' hg hu
    have hp : 0 < a := by
      by_contra! ha₀
      have h : B.filter (fun x => x ≤ a) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        obtain ⟨hxb,hx⟩ := mem_filter.mp hx
        have := (mem_Icc.mp (hb hxb)).1
        omega
      have h' : B.card ≤ q*(B.filter (fun x => x ≤ a)).card := Nat.find_spec hg
      rw [h,card_empty,mul_zero] at h'
      omega
    refine ⟨a, by omega, Nat.find_spec hg, ?_⟩
    have hm : ¬ B.card ≤ q*(B.filter (fun x => x ≤ a-1)).card :=
      Nat.find_min hg (show a-1 < a by omega)
    have he : (B.filter (fun x => x ≤ a-1)).card + (B.filter (fun x => a ≤ x)).card = B.card := by
      have eq : B.filter (fun x => a ≤ x) = B.filter (fun x => ¬x ≤ a-1) := by
        ext x
        simp only [mem_filter, show (a ≤ x) ↔ ¬x ≤ a-1 by omega]
      rw [eq, card_filter_add_card_filter_not]
    have h := congrArg (fun b => q*b) he
    rw [mul_add] at h
    rw [Nat.sub_mul, one_mul]
    omega

  -- After trimming, the union of the two window families has length at most L+a+w.
  have sparse_windows {B U V : Finset ℕ} {k L q a : ℕ}
      (hk : 0 < k) (hq : q = 32*k) (hb : B ⊆ Icc 1 L) (hs : Sid B)
      (hn : 0 < B.card) (ha : 3*a ≤ L)
      (ht : (q-1)*B.card ≤ q*(B.filter (fun x => a ≤ x)).card)
      (hu : U ⊆ range (2*a+B.card^2/q)) (hv : V ⊆ range (2*a+B.card^2/q))
      (hm : q*B.card ≤ U.card) (he : U.card = V.card) (hd : q*edges B U V ≤ U.card^2) :
      6*k*B.card^2 ≤ (4*k+1)*L := by
    let T := B.filter (fun x => a ≤ x)
    let W := 2*a+B.card^2/q
    let R := Ico a (L+W)
    have hsub : T ⊆ B := filter_subset _ _
    have cover (P : Finset ℕ) (hp : P ⊆ range W) : covers T P R := by
      intro x hx i hi
      obtain ⟨hx',hxa⟩ := mem_filter.mp hx
      have hxL := (mem_Icc.mp (hb hx')).2
      have hiW := mem_range.mp (hp hi)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    have hr : 3*q*R.card ≤ 4*q*L+3*B.card^2 := by
      have h₁ := Nat.mul_le_mul_left q ha
      have h₂ := Nat.mul_div_le (B.card^2) q
      have heq : R.card = L+a+B.card^2/q := by
        unfold R W
        rw [Nat.card_Ico, show L + (2*a+B.card^2/q) = L+a+B.card^2/q+a by ring, Nat.add_sub_cancel]
      rw [heq]
      nlinarith only [h₁,h₂]
    have h := twoWindow (monoSid hs hsub) (cover U hu) (cover V hv) he
    have hqpos : 0 < q := by omega
    have hmpos := lt_of_lt_of_le (Nat.mul_pos hqpos hn) hm
    apply numeric hk hq hmpos hm ht hr hd
    apply h.trans
    apply Nat.mul_le_mul_left
    have h₁ := Nat.mul_le_mul_left U.card (card_le_card hsub)
    have h₂ := cross_bound hs hsub U V
    nlinarith only [h₁,h₂]

  have empty_prefix {B : Finset ℕ} {a : ℕ}
      (ht : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x + y + z ∉ B) :
      let A := B.filter (fun x => x ≤ a)
      let U := A.image (fun x => a - x)
      let V := A.image (fun x => a + x)
      U.card = A.card ∧ V.card = A.card ∧ edges B U V = 0 := by
    intro A U V
    refine ⟨card_image_of_injOn ?_, card_image_of_injOn ?_, ?_⟩
    · intro x hx y hy h
      have h₁ := (mem_filter.mp (show x ∈ A from hx)).2
      have h₂ := (mem_filter.mp (show y ∈ A from hy)).2
      dsimp only at h
      omega
    · intro x _ y _ h
      exact Nat.add_left_cancel h
    · apply sum_eq_zero
      intro i hi
      apply sum_eq_zero
      intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx
      obtain ⟨hy,_⟩ := mem_filter.mp hy
      unfold seen
      apply if_neg
      rintro ⟨_, ⟨z,w⟩,hp⟩
      simp only [mem_filter,mem_product] at hp
      obtain ⟨⟨hz,hw⟩,he⟩ := hp
      exact ht x hx y hy w hw ((show x+y+w=z by omega).symm ▸ hz)

  -- A counterexample has high internal overlap for every large short shift set.
  have sparse_self {B U : Finset ℕ} {k L q : ℕ} (hk : 0 < k) (hq : q = 32*k)
      (hb : B ⊆ Icc 1 L) (hs : Sid B) (hn : 0 < B.card)
      (hu : U ⊆ range (B.card^2/q)) (hm : q*B.card ≤ U.card)
      (hd : 3*edges B U U ≤ 2*U.card^2) : 6*k*B.card^2 ≤ (4*k+1)*L := by
    let R := range (L+B.card^2/q)
    have hc : covers B U R := fun _ hx _ hi => inside hb hx (hu hi)
    have h := sum_mul_sq_le_sq_mul_sq R (fun _ => (1:ℕ)) (window B U)
    simp only [one_mul, one_pow, sum_const, smul_eq_mul, mul_one, mass hc] at h
    have hw : (∑ x ∈ R, window B U x ^ 2) = cross B U U := by
      simp only [sq, winDot hc]
    rw [hw] at h
    have hqpos : 0 < q := by omega
    have hpos := lt_of_lt_of_le (Nat.mul_pos hqpos hn) hm
    have hupp : 3*q*cross B U U ≤ (3+2*q)*U.card^2 := by
      have hcross := cross_bound hs (Subset.refl B) U U
      nlinarith only [Nat.mul_le_mul_left (3*q) hcross,Nat.mul_le_mul_left U.card hm,
        Nat.mul_le_mul_left q hd]
    have hR : q*R.card ≤ q*L+B.card^2 := by
      unfold R
      rw [card_range,mul_add]
      exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
    have h₂ : 3*q^2*B.card^2 ≤ (q*L+B.card^2)*(3+2*q) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < U.card^2 by positivity)
      nlinarith only [Nat.mul_le_mul hR hupp,Nat.mul_le_mul_left (3*q^2) h]
    have hconst : (4*k+1)*(3+2*q)+6*k*q*(3+2*q) ≤ (4*k+1)*(3*q^2) := by
      rw [hq]
      nlinarith
    apply Nat.le_of_mul_le_mul_left _ (show 0 < q*(3+2*q) by positivity)
    nlinarith only [Nat.mul_le_mul_left (4*k+1) h₂, Nat.mul_le_mul_right (B.card^2) hconst]

  -- Control collisions when making many translates of either copy of the prefix.
  have grow {X P : Finset ℕ} {b q : ℕ} (hs : Sid X)
      (hb : 0 < b) (h : b ≤ q*X.card) (hp : P.card = 2*q^2) (hq : 2*q^3 ≤ b) :
      q*b ≤ ((X ×ˢ P).image (fun p => p.1+p.2)).card := by
    let Z := (X ×ˢ P).image (fun p => p.1+p.2)
    have hc : covers X P Z :=
      fun x hx i hi => mem_image.mpr ⟨(x,i), mem_product.mpr ⟨hx,hi⟩,rfl⟩
    have hw := oneWindow hs hc
    have hpos : 0 < q := Nat.pos_of_ne_zero (by intro hz; rw [hz,zero_mul] at h; omega)
    have hX : 0 < X.card := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at h; omega)
    have hP : 0 < P.card := by rw [hp]; positivity
    have hpx : P.card ≤ X.card := by
      apply Nat.le_of_mul_le_mul_left _ hpos
      rw [hp]
      nlinarith
    have he : P.card * X.card ≤ 2*Z.card := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hP hX)
      nlinarith only [hw, Nat.mul_le_mul_left (Z.card*P.card) hpx]
    change q*b ≤ Z.card
    rw [hp] at he
    nlinarith only [he,Nat.mul_le_mul_left q h]


  have expanded_sum (X P : Finset ℕ) (f : ℕ → ℕ) :
      (∑ u ∈ expandBy X P, f u) ≤ ∑ i ∈ P, ∑ x ∈ X, f (x+i) := by
    let g := fun p : ℕ × ℕ => p.1+p.2
    have hm : ∀ p ∈ X ×ˢ P, g p ∈ expandBy X P :=
      fun p hp => mem_image.mpr ⟨p,hp,rfl⟩
    calc
      _ ≤ ∑ z ∈ expandBy X P, ∑ p ∈ (X ×ˢ P).filter (fun p => g p=z), f (g p) := by
        apply sum_le_sum
        intro z hz
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
        exact single_le_sum (f:=fun p => f (g p)) (fun _ _ => Nat.zero_le _)
          (mem_filter.mpr ⟨hp, rfl⟩)
      _ = _ := by rw [sum_fiberwise_of_maps_to hm, sum_product_right]

  have cost_bound (B X Y P Q : Finset ℕ) (he : ∀ i ∈ P, ∀ j ∈ Q, i < j) :
      edges B (expandBy X P) (expandBy Y Q) ≤ ∑ i ∈ P, ∑ j ∈ Q, cost B X Y i j := by
    apply (expanded_sum X P (fun x => ∑ y ∈ expandBy Y Q, seen B x y)).trans
    apply sum_le_sum
    intro i hi
    refine (sum_le_sum (fun x _ => expanded_sum Y Q (seen B (x+i)))).trans ?_
    rw [sum_comm]
    apply sum_le_sum
    intro j hj
    unfold cost
    rw [if_neg (he i hi j hj).ne]

  have shift_sidon {B : Finset ℕ} {a : ℕ} (hs : Sid B) :
      let A := B.filter (fun x => x ≤ a)
      Sid (A.image (fun x => a-x)) ∧ Sid (A.image (fun x => a+x)) := by
    intro A
    constructor
    · intro x hx y hy z hz w hw hxy he
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
      obtain ⟨hx,hxa⟩ := mem_filter.mp hx'
      obtain ⟨hy,hya⟩ := mem_filter.mp hy'
      obtain ⟨hz,hza⟩ := mem_filter.mp hz'
      obtain ⟨hw,hwa⟩ := mem_filter.mp hw'
      have := hs y hy x hx w hw z hz (by omega) (by omega)
      omega
    · intro x hx y hy z hz w hw hxy he
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
      obtain ⟨z,hz',rfl⟩ := mem_image.mp hz
      obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
      have ht := monoSid hs (show A ⊆ B from filter_subset _ _)
      have := ht x hx' y hy' z hz' w hw' (by omega) (by omega)
      omega

  -- For ordered offsets the difference is x+y+(j-i). Split at the lower endpoint.
  have lag_charge (B : Finset ℕ) (a i j : ℕ) (hij : i < j) :
      let A := B.filter (fun x => x ≤ a)
      let X := A.image (fun x => a-x)
      let Y := A.image (fun x => a+x)
      cost B X Y i j ≤ lag B A A (j-i) + lag B A (B \ A) (j-i) := by
    intro A X Y
    have hin : Set.InjOn (fun x => a-x) (A : Set ℕ) := by
      intro x hx y hy h
      have hx' := (mem_filter.mp (show x ∈ A from hx)).2
      have hy' := (mem_filter.mp (show y ∈ A from hy)).2
      dsimp only at h
      omega
    have hip : Set.InjOn (fun x => a+x) (A : Set ℕ) := by
      intro x _ y _ h
      exact Nat.add_left_cancel h
    unfold cost X Y lag
    rw [if_neg hij.ne, sum_image hin, ← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    rw [sum_image hip, ← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have hxa := (mem_filter.mp hx).2
    unfold seen
    split
    · rename_i h
      obtain ⟨_,⟨w,z⟩,hp⟩ := h
      simp only [mem_filter,mem_product] at hp
      obtain ⟨⟨hw,hz⟩,he⟩ := hp
      have e : x+y+z+(j-i) = w := by omega
      by_cases ht : z ∈ A
      · rw [if_pos (show ∃ z ∈ A, x+y+z+(j-i) ∈ B from ⟨z,ht,by rwa [e]⟩)]
        omega
      · rw [if_pos (show ∃ z ∈ B \ A, x+y+z+(j-i) ∈ B from ⟨z,mem_sdiff.mpr ⟨hz,ht⟩,by rwa [e]⟩)]
        omega
    · exact Nat.zero_le _

  have amplify {B : Finset ℕ} {q a : ℕ} (hs : Sid B)
      (ht : ∀ x ∈ B, ∀ y ∈ B, ∀ z ∈ B, x+y+z ∉ B)
      (hb : 0 < B.card) (hq : 2*q^3 ≤ B.card)
      (hr : B.card ≤ q*(B.filter (fun x => x ≤ a)).card) :
      let A := B.filter (fun x => x ≤ a)
      let X := A.image (fun x => a-x)
      let Y := A.image (fun x => a+x)
      let w := B.card^2/q
      ∀ P ⊆ range w, ∀ Q ⊆ range w, P.card = 2*q^2 → Q.card = 2*q^2 →
      (∀ i ∈ P, ∀ j ∈ Q, i < j) →
      (∑ i ∈ P, ∑ j ∈ Q, cost B X Y i j) ≤ q*B.card^2 →
      ∃ U ⊆ range (2*a+w), ∃ V ⊆ range (2*a+w),
        q*B.card ≤ U.card ∧ U.card = V.card ∧ q*edges B U V ≤ U.card^2 := by
    intro A X Y w P hp Q hQ hn hn' hPQ hc
    obtain ⟨hx,hy⟩ := shift_sidon (a := a) hs
    obtain ⟨hX,hY,_⟩ := empty_prefix (a := a) ht
    have hgX : q*B.card ≤ (expandBy X P).card :=
      grow hx hb (by rw [hX]; exact hr) hn hq
    have hgY : q*B.card ≤ (expandBy Y Q).card :=
      grow hy hb (by rw [hY]; exact hr) hn' hq
    obtain ⟨U,hu,hu'⟩ := exists_subset_card_eq hgX
    obtain ⟨V,hv,hv'⟩ := exists_subset_card_eq hgY
    have he : edges B U V ≤ edges B (expandBy X P) (expandBy Y Q) := by
      unfold edges
      exact (sum_le_sum (s := U) (fun i _ => sum_le_sum_of_subset
        (f := seen B i) hv)).trans (sum_le_sum_of_subset hu)
    have hcost := he.trans ((cost_bound B X Y P Q hPQ).trans hc)
    refine ⟨U, ?_, V, ?_, hu'.ge, hu'.trans hv'.symm, ?_⟩
    · intro t ht'
      obtain ⟨⟨x,i⟩,hxi,rfl⟩ := mem_image.mp (hu ht')
      obtain ⟨hx,hi⟩ := mem_product.mp hxi
      obtain ⟨x',_,he⟩ := mem_image.mp hx
      have hi' := mem_range.mp (hp hi)
      apply mem_range.mpr
      dsimp only at he ⊢
      omega
    · intro t ht'
      obtain ⟨⟨y,j⟩,hyj,rfl⟩ := mem_image.mp (hv ht')
      obtain ⟨hy,hj⟩ := mem_product.mp hyj
      obtain ⟨y',hy',he⟩ := mem_image.mp hy
      have hya := (mem_filter.mp hy').2
      have hj' := mem_range.mp (hQ hj)
      apply mem_range.mpr
      dsimp only at he ⊢
      omega
    · rw [hu',mul_pow, sq q, mul_assoc]
      exact Nat.mul_le_mul_left q hcost

  -- The test length depends on k and the two Ramsey parameters alone.
  intro h₁ h₂ k hk
  obtain ⟨r,hr⟩ := h₁ k hk
  obtain ⟨s,hs₀⟩ := h₂ k hk
  let q := 32*k
  let M := 2^(2^(2*q^2+2*q^2+s)+r)
  obtain ⟨n₁,hn₁⟩ := hr M
  obtain ⟨n₂,hn₂⟩ := hs₀ M
  refine ⟨n₁+n₂+2*q^3+M*q+1, ?_⟩
  intro L B hb hn hIso hd _ _
  have hpos : 0 < B.card := by omega
  have hqp : 0 < q := by unfold q; omega
  have hs : Sid B := hIso.1
  obtain ⟨a,ha,hl,ht⟩ := cutoff (q := q) (by unfold q; omega) hb hd hpos
  by_contra hno
  have hdense (U : Finset ℕ) (hu : U ⊆ range (B.card^2/q)) (hm : q*B.card ≤ U.card) :
      2*U.card^2 < 3*edges B U U := by
    by_contra! he
    exact hno (sparse_self hk rfl hb hs hpos hu hm he)
  have hpB : ∀ x ∈ B, 0 < x := fun x hx => (mem_Icc.mp (hb hx)).1
  let A := B.filter (fun x => x ≤ a)
  let X := A.image (fun x => a-x)
  let Y := A.image (fun x => a+x)
  have hf := hn₁ B a (by omega) hpB hs hIso.2 hl ht hdense
  have hg := hn₂ B a (by omega) hpB hs hIso.2 hl ht hdense
  have hM : M ≤ B.card^2/q := by
    apply (Nat.le_div_iff_mul_le hqp).mpr
    exact (show M*q ≤ B.card by omega).trans (by nlinarith only [hpos])
  have hm := range_mono hM
  obtain ⟨P,hp,Q,hQ,hnp,hnq,ho,hcost⟩ := collect (r := r) (s := s) (M := M)
    (b := B.card) hqp (le_refl _) (lag B A A) (lag B A (B \ A)) hf hg
  have hc : (∑ i ∈ P, ∑ j ∈ Q, cost B X Y i j) ≤ q*B.card^2 := by
    apply le_trans _ hcost
    exact sum_le_sum (fun i hi => sum_le_sum (fun j hj => lag_charge B a i j (ho i hi j hj)))
  have hqbig : 2*q^3 ≤ B.card := by omega
  obtain ⟨U,hu,V,hv,hc₁,hc₂,hc₃⟩ := amplify hs hIso.2 hpos hqbig hl
    P (hp.trans hm) Q (hQ.trans hm) hnp hnq ho hc
  exact hno (sparse_windows hk rfl hb hs hpos ha ht hu hv hc₁ hc₂ hc₃)

end OMA.R_Erdos864_erdos_864_R2_H2_R2_H1_R1
