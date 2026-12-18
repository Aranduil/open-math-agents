import OMAStatements.S_opg_sets_with_distinct_subset_sums
import Mathlib
open scoped BigOperators
open OMA.S_opg_sets_with_distinct_subset_sums
namespace DistinctConstruction

lemma binBound (t : ℕ) (a : Fin t → ℤ) (ha : ∀ i, |a i| ≤ 1) :
    |∑ i, a i * (2 : ℤ)^i.val| ≤ 2^t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    have H := ih (fun i => a i.castSucc) (fun i => ha i.castSucc)
    have H' := abs_add_le (∑ i : Fin t, a i.castSucc * (2 : ℤ)^i.val) (a (Fin.last t) * (2 : ℤ)^t)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2^t)] at H'
    have := mul_le_mul_of_nonneg_right (ha (Fin.last t)) (by positivity : (0 : ℤ) ≤ 2^t)
    rw [pow_succ]
    linarith

lemma binZero (t : ℕ) (a : Fin t → ℤ) (ha : ∀ i, |a i| ≤ 1)
    (hz : ∑ i, a i * (2 : ℤ)^i.val = 0) : a = 0 := by
  induction t with
  | zero => funext i; exact Fin.elim0 i
  | succ t ih =>
    rw [Fin.sum_univ_castSucc] at hz
    simp only [Fin.val_castSucc, Fin.val_last] at hz
    have H := binBound t (fun i => a i.castSucc) (fun i => ha i.castSucc)
    have hl : a (Fin.last t) = 0 := by
      have hh : |a (Fin.last t) * (2 : ℤ)^t| ≤ 2^t - 1 := by
        rw [show a (Fin.last t) * (2 : ℤ)^t = -(∑ i : Fin t, a i.castSucc * (2 : ℤ)^i.val) by linarith, abs_neg]
        exact H
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2^t)] at hh
      by_contra h
      have hp : 1 ≤ |a (Fin.last t)| := by have := abs_pos.mpr h; omega
      have := mul_le_mul_of_nonneg_right hp (by positivity : (0 : ℤ) ≤ 2^t)
      linarith
    rw [hl, zero_mul, add_zero] at hz
    have h := ih (fun i => a i.castSucc) (fun i => ha i.castSucc) hz
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact hl
    · exact congrFun h j

lemma realize {ι : Type} [Fintype ι] (a : ι → ℕ) (n : ℕ)
    (ha : ∀ i, 1 ≤ a i ∧ a i ≤ n)
    (hd : ∀ p : ι → ℤ, (∀ i, |p i| ≤ 1) → ∑ i, p i * (a i : ℤ) = 0 → p = 0) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ HasDistinctSubsetSums S ∧ S.card = Fintype.card ι := by
  classical
  have hi : Function.Injective a := by
    intro j k hjk
    by_contra hn
    let p : ι → ℤ := fun i => (if i = j then 1 else 0) - (if i = k then 1 else 0)
    have hp := hd p (by intro i; dsimp [p]; split <;> split <;> norm_num) (by
      simp [p, sub_mul, Finset.sum_sub_distrib, hjk])
    have := congrFun hp j
    simp [p, hn] at this
  let S := Finset.univ.image a
  refine ⟨S, ?_, ?_, Finset.card_image_of_injective _ hi⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr (ha i)
  · intro U V hU hV he
    let b (W : Finset ℕ) (i : ι) : ℤ := if a i ∈ W then 1 else 0
    have hs (W : Finset ℕ) (hW : W ⊆ S) : ∑ i, b W i * (a i : ℤ) = (∑ x ∈ W, x : ℕ) := by
      have hWI : (Finset.univ.filter (fun i => a i ∈ W)).image a = W := by
        ext x
        constructor
        · intro hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hW hx)
          exact Finset.mem_image.mpr ⟨i, by simp [hx], rfl⟩
      rw [← hWI, Nat.cast_sum, Finset.sum_image (fun i _ j _ h => hi h), Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      dsimp [b]
      split <;> simp_all
    let p := fun i => b U i - b V i
    have hp := hd p (by intro i; dsimp [p, b]; split <;> split <;> norm_num) (by
      simp only [p, sub_mul, Finset.sum_sub_distrib, hs U hU, hs V hV]
      exact sub_eq_zero.mpr (congrArg (fun x : ℕ => (x : ℤ)) he))
    ext x
    by_cases hx : x ∈ S
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      have hh := congrFun hp i
      change p i = 0 at hh
      by_cases hxU : a i ∈ U <;> by_cases hxV : a i ∈ V <;> simp [p, b, hxU, hxV] at hh ⊢
    · exact iff_of_false (fun h => hx (hU h)) (fun h => hx (hV h))

lemma transfer (r q : ℕ) (hq : 0 < q) (c : Fin r → ℤ)
    (hc : ∀ i, 0 ≤ c i ∧ c i < q)
    (hd : ∀ p : Fin r → ℤ, (∀ i, |p i| ≤ 1) →
      ∑ i, p i = 0 → (q : ℤ) ∣ (∑ i, p i * c i) → p = 0) :
    ∃ n : ℕ, 0 < n ∧ ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 n ∧ HasDistinctSubsetSums S ∧
      (n : ℝ) / 2 ^ S.card ≤ 2 * ((q : ℝ) / 2 ^ r) := by
  let t := r+1
  let B : ℤ := (2^t + r) * q
  let n : ℕ := (2^t + r + 1) * q
  let w : Fin t ⊕ Fin r → ℤ := Sum.elim (fun i => (2:ℤ)^i.val * q) (fun i => B + c i)
  have hB : 0 < B := by dsimp [B]; positivity
  have hn : (n : ℤ) = B + q := by push_cast [n, B]; ring
  have hw (i) : 1 ≤ w i ∧ w i ≤ n := by
    cases i with
    | inl i =>
      dsimp [w, Sum.elim]
      constructor
      · have : 0 < (2:ℤ)^i.val * q := by positivity
        omega
      · rw [hn]
        have H : (2:ℤ)^i.val ≤ 2^t := pow_le_pow_right₀ (by norm_num) i.isLt.le
        dsimp [B]
        nlinarith [mul_le_mul_of_nonneg_right H (by positivity : (0:ℤ) ≤ q),
          mul_nonneg (by positivity : (0:ℤ) ≤ r) (by positivity : (0:ℤ) ≤ q)]
    | inr i => dsimp [w, Sum.elim]; rw [hn]; obtain ⟨_, _⟩ := hc i; omega
  have hwc (i) : (↑(w i).toNat : ℤ) = w i := Int.toNat_of_nonneg (by have := (hw i).1; omega)
  obtain ⟨S, hS, hDS, hcard⟩ := realize (fun i => (w i).toNat) n (by
    intro i
    exact_mod_cast (show (1:ℤ) ≤ ↑(w i).toNat ∧ (↑(w i).toNat:ℤ) ≤ n by rw [hwc]; exact hw i)) (by
    intro p hp hz
    simp only [hwc, Fintype.sum_sum_type, w, Sum.elim_inl, Sum.elim_inr] at hz
    let a : Fin t → ℤ := fun i => p (.inl i)
    let b : Fin r → ℤ := fun i => p (.inr i)
    let A : ℤ := ∑ i, a i * 2^i.val
    let C : ℤ := ∑ i, b i * c i
    let D : ℤ := ∑ i, b i
    have hz' : A * q + D * B + C = 0 := by
      simpa [A, C, D, a, b, mul_assoc, add_assoc, mul_add, Finset.sum_add_distrib, Finset.sum_mul] using hz
    have hA : |A| ≤ 2^t - 1 := binBound _ _ (fun i => hp (.inl i))
    have hC : |C| ≤ r * q := by
      calc
        |C| ≤ ∑ i : Fin r, |b i * c i| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _ : Fin r, (q:ℤ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul, abs_of_nonneg (hc i).1]
          have := mul_le_mul_of_nonneg_right (hp (.inr i)) (hc i).1
          dsimp [b]
          linarith [(hc i).2]
        _ = r * q := by simp
    have herr : |A * q + C| < B := by
      have H := abs_add_le (A * q) C
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ q)] at H
      have := mul_le_mul_of_nonneg_right hA (by positivity : (0:ℤ) ≤ q)
      dsimp [B]
      nlinarith
    have hD : D = 0 := by
      by_contra h
      have H : |D| ≥ 1 := by have := abs_pos.mpr h; omega
      have hh := mul_le_mul_of_nonneg_right H hB.le
      rw [show A * (q:ℤ) + C = -(D * B) by linarith, abs_neg, abs_mul, abs_of_pos hB] at herr
      linarith
    have hb : b = 0 := hd _ (fun i => hp (.inr i)) hD (by
      use -A
      rw [hD, zero_mul, add_zero] at hz'
      linarith)
    have hCz : C = 0 := by simp [C, hb]
    rw [hD, hCz, zero_mul, add_zero, add_zero] at hz'
    have ha : a = 0 := binZero _ _ (fun i => hp (.inl i))
      ((mul_eq_zero.mp hz').resolve_right (by positivity))
    funext i
    cases i with
    | inl i => exact congrFun ha i
    | inr i => exact congrFun hb i)
  refine ⟨n, by dsimp [n]; positivity, S, hS, hDS, ?_⟩
  rw [hcard, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, pow_add]
  have ht : (r:ℝ) + 1 ≤ 2^t := by
    exact_mod_cast (Nat.lt_two_pow_self (n := t)).le.trans' (show r+1 = t from rfl).le
  have hn' : (n : ℝ) ≤ 2 * 2^t * q := by
    push_cast [n]
    nlinarith [mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ q)]
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (n : ℝ) ≤ 2 * 2^t * q := hn'
    _ = 2 * ((q:ℝ) / 2 ^ r) * (2^t * 2^r) := by field_simp

noncomputable def avg (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | k+1 => (avg f k + f (k+1)) / 2
noncomputable def step (w : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ := avg f (w-j)
noncomputable def prob (w : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun j => if j = 0 then 1 else 0
  | l+1 => step w (prob w l)
noncomputable def mass (w : ℕ) (f : ℕ → ℝ) : ℝ := f 0 + ∑ i ∈ Finset.range (w+1), f i

lemma massStep (w : ℕ) (f : ℕ → ℝ) : mass w (step w f) = mass w f := by
  have h (k : ℕ) : avg f k + ∑ i ∈ Finset.range (k+1), avg f i = mass k f := by
    induction k with
    | zero => simp [avg, mass]
    | succ k ih =>
      unfold mass at ih ⊢
      simp only [Finset.sum_range_succ (n := k+1), avg]
      linarith
  unfold mass step
  rw [Finset.sum_flip (n := w) (f := avg f)]
  simpa [mass] using h w

lemma avgLower (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (k : ℕ) :
    mass k f ≤ 2 * 2^k * avg f k := by
  induction k with
  | zero => simp [mass, avg]; linarith
  | succ k ih =>
    rw [mass, Finset.sum_range_succ, avg, pow_succ]
    unfold mass at ih
    have H := mul_nonneg (show 0 ≤ 2 * (2:ℝ)^k - 1 by
      have : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num); linarith) (hf (k+1))
    linarith only [ih, H]

lemma stepLower (w : ℕ) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (j : ℕ) :
    f 0 ≤ 2^w * step w f j := by
  have H (k : ℕ) : f 0 ≤ 2^k * avg f k := by
    induction k with
    | zero => simp [avg]
    | succ k ih => rw [pow_succ, avg]; nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) (hf (k+1))]
  have hpos (k : ℕ) : 0 ≤ avg f k := by
    induction k with
    | zero => exact hf 0
    | succ k ih => dsimp [avg]; linarith [hf (k+1)]
  exact (H (w-j)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)) (hpos _))

lemma stepSub (w : ℕ) (f : ℕ → ℝ) (C : ℝ) (j : ℕ) :
    step w (fun i => C - f i) j = C - step w f j := by
  unfold step
  generalize w-j=k
  induction k with
  | zero => rfl
  | succ k ih => simp only [avg, ih]; ring

lemma probSmall (w : ℕ) : ∃ m > 0, prob w (2*m) 0 ≤ 3 / ((w:ℝ)+2) := by
  let M : ℝ := w+2
  let δ : ℝ := 1 / (2*((2:ℝ)^w)^2)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM' : 1 ≤ M := by dsimp [M]; linarith [show 0 ≤ (w:ℝ) by positivity]
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1 := by
    dsimp [δ]
    apply (div_le_one (by positivity)).2
    have : (1:ℝ) ≤ 2^w := one_le_pow₀ (by norm_num)
    nlinarith
  have hmass (l : ℕ) : mass w (prob w l) = 2 := by
    induction l with
    | zero => norm_num [mass, prob, Finset.sum_ite_eq']
    | succ l ih => exact (massStep w _).trans ih
  have hupper (m : ℕ) (j : ℕ) : prob w (2*m) j ≤ 2/M + (1-δ)^m := by
    induction m generalizing j with
    | zero =>
      change (if j=0 then 1 else 0) ≤ _
      simp only [pow_zero]
      split <;> linarith [show 0 ≤ 2/M by positivity]
    | succ m ih =>
      let C : ℝ := 2/M + (1-δ)^m
      let f := prob w (2*m)
      let g := fun i => C - f i
      have hg (i) : 0 ≤ g i := sub_nonneg.mpr (ih i)
      have hgm : mass w g = M*C-2 := by
        have H : mass w f = 2 := hmass (2*m)
        simp only [mass, g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at H ⊢
        push_cast
        dsimp [M]
        linarith only [H]
      have h := avgLower g hg w
      have h' := stepLower w (step w g) (fun i => nonneg_of_mul_nonneg_right ((hg 0).trans (stepLower w g hg i)) (by positivity)) j
      have HH : mass w g ≤ (2*((2:ℝ)^w)^2) * step w (step w g) j := by
        calc
          mass w g ≤ (2 * 2^w) * step w g 0 := by simpa [step] using h
          _ ≤ (2 * 2^w) * (2^w * step w (step w g) j) := mul_le_mul_of_nonneg_left h' (by positivity)
          _ = _ := by ring
      have H := mul_le_mul_of_nonneg_left HH hδ.le
      have hδmul : δ * (2 * ((2:ℝ)^w)^2) = 1 := by dsimp [δ]; field_simp
      rw [← mul_assoc, hδmul, one_mul, hgm] at H
      have HH' : step w (step w g) j = C - step w (step w f) j := by
        unfold g
        rw [show step w (fun i => C - f i) = fun i => C - step w f i by funext i; exact stepSub w f C i, stepSub]
      rw [HH'] at H
      have HM : M*C-2 = M*(1-δ)^m := by dsimp [C]; field_simp; ring
      rw [HM] at H
      have Hpos := mul_nonneg hδ.le (pow_nonneg (sub_nonneg.mpr hδ') m)
      have Hle := mul_le_mul_of_nonneg_right hM' Hpos
      have he : prob w (2*(m+1)) j = step w (step w f) j := by rw [show 2*(m+1)=2*m+1+1 by omega]; rfl
      rw [he, pow_succ]
      unfold C at H
      nlinarith only [H, Hle]
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-δ by linarith) (show 1-δ<1 by linarith)
  have he := (tendsto_order.1 ht).2 (1/M) (by positivity)
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 he
  refine ⟨m+1, by omega, ?_⟩
  have h := hupper (m+1) 0
  have hh := hm (m+1) (by omega)
  change prob w (2*(m+1)) 0 ≤ 3/M
  linarith [show 2/M + 1/M = 3/M by ring]

def jump (w L j : ℕ) : ℕ :=
  if j / w + 1 < L then (j / w + 1) * w + (w - j % w) else 0

lemma representation {w j L : ℕ} (hw : 0 < w) (hj : j < L*w) :
    j/w < L ∧ j%w < w ∧ j/w*w+j%w = j := by
  exact ⟨(Nat.div_lt_iff_lt_mul hw).2 hj, Nat.mod_lt _ hw, by simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div j w⟩

lemma divmod {w t s : ℕ} (hs : s < w) :
    (t*w+s)/w = t ∧ (t*w+s)%w = s := by
  have hw : 0 < w := by omega
  constructor
  · rw [show t*w+s = s+w*t by ring, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hs, zero_add]
  · simp [Nat.mod_eq_of_lt hs]

lemma rowBound {w L t j : ℕ} (ht : t < L) (hj : j ≤ w) : t*w+j ≤ L*w := by
  calc
    t*w+j ≤ (t+1)*w := by rw [Nat.add_mul]; omega
    _ ≤ L*w := Nat.mul_le_mul_right w (by omega)

lemma jumpAt {w L t s : ℕ} (hs : s < w) :
    jump w L (t*w+s) = if t+1 < L then (t+1)*w+(w-s) else 0 := by
  simp [jump, (divmod (t := t) hs).1, (divmod (t := t) hs).2]

lemma jumpRange {w L i : ℕ} (hw : 0 < w) (hi : i ≤ L*w) :
    jump w L i = 0 ∨ (i+2 ≤ jump w L i ∧ jump w L i ≤ L*w) := by
  rcases hi.eq_or_lt with he | hl
  · left; rw [he, show L*w = L*w+0 by simp, jumpAt hw]; simp
  · obtain ⟨ht, hs, he⟩ := representation hw hl
    rw [← he, jumpAt hs]
    split
    · rename_i ht'
      exact Or.inr ⟨by rw [Nat.add_mul]; omega, rowBound ht' (Nat.sub_le ..)⟩
    · exact Or.inl rfl

lemma jumpIncoming {w L t s i : ℕ} (hw : 0 < w) (ht : t < L) (hs : 0 < s) (hs' : s ≤ w)
    (hi : i ≤ L*w) : jump w L i = t*w+s ↔ 0 < t ∧ i = (t-1)*w+(w-s) := by
  have hpos : 0 < t*w+s := by omega
  constructor
  · intro hj
    have hi' : i < L*w := by
      rcases hi.eq_or_lt with he | hl
      · rw [he, show L*w = L*w+0 by simp, jumpAt hw, if_neg (by omega)] at hj
        omega
      · exact hl
    obtain ⟨_, hu, he⟩ := representation hw hi'
    obtain ⟨a,b,ha,hb,hab⟩ : ∃ a b, a < L ∧ b < w ∧ a*w+b=i :=
      ⟨i/w,i%w,(Nat.div_lt_iff_lt_mul hw).2 hi',hu,he⟩
    rw [← hab, jumpAt hb] at hj
    split at hj
    · have hdm1 := (divmod (t := a+1) (s := w-b-1) (by omega : w-b-1 < w)).1
      have hdm2 := (divmod (t := t) (s := s-1) (by omega : s-1 < w)).1
      have he' : (a+1)*w+(w-b-1) = t*w+(s-1) := by omega
      rw [he', hdm2] at hdm1
      rw [← hdm1] at hj
      exact ⟨by omega, by rw [show t-1 = a by omega]; omega⟩
    · omega
  · rintro ⟨ht', rfl⟩
    rw [jumpAt (by omega : w-s<w), if_pos (by omega), show t-1+1=t by omega,
      show w-(w-s)=s by omega]

lemma jumpRoot {w L i : ℕ} (hw : 0 < w) (h : jump w L i = 0) : (L-1)*w ≤ i := by
  have hmod := Nat.mod_lt i hw
  have he : i/w*w+i%w=i := by simpa [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div i w
  have hh : ¬ i/w+1 < L := by
    intro hh
    have hp : 0 < (i/w+1)*w+(w-i%w) := Nat.add_pos_right _ (Nat.sub_pos_of_lt hmod)
    rw [jump, if_pos hh] at h
    exact hp.ne' h
  have hd : L ≤ i/w+1 := Nat.le_of_not_gt hh
  have hh' : L-1 ≤ i/w := by simpa using Nat.sub_le_sub_right hd 1
  calc
    (L-1)*w ≤ i/w*w := Nat.mul_le_mul_right w hh'
    _ ≤ i/w*w+i%w := Nat.le_add_right ..
    _ = i := he

noncomputable def hit (w L i : ℕ) := prob w (L-i/w) (i%w)

lemma hitAt {w L t s : ℕ} (hw : 0 < w) (ht : t < L) (hs : s ≤ w) :
    hit w L (t*w+s) = prob w (L-t) s := by
  rcases hs.eq_or_lt with h | h
  · subst s
    have hh := divmod (t := t+1) (s := 0) hw
    unfold hit
    rw [show t*w+w=(t+1)*w+0 by ring, hh.1, hh.2, show L-t=(L-(t+1))+1 by omega]
    simp [prob, step, avg]
  · simp [hit, (divmod (t := t) h).1, (divmod (t := t) h).2]

lemma hitRec {w L i : ℕ} (hw : 0 < w) (hi : i < L*w) :
    2*hit w L i = hit w L (i+1) + if jump w L i=0 then 0 else hit w L (jump w L i) := by
  obtain ⟨ht,hs,he⟩ := representation hw hi
  let t := i/w
  let s := i%w
  change t < L at ht
  change s < w at hs
  change t*w+s=i at he
  have hr : 2*prob w (L-t) s = prob w (L-t) (s+1)+prob w (L-(t+1)) (w-s) := by
    rw [show L-t=L-(t+1)+1 by omega]
    simp only [prob, step, show w-s=(w-(s+1))+1 by omega, avg]
    ring
  rw [← he, add_assoc, hitAt hw ht hs.le, hitAt hw ht (by omega : s+1 ≤ w), jumpAt hs, hr]
  split
  · rename_i h
    have hp : (t+1)*w+(w-s) ≠ 0 := by omega
    rw [if_neg hp, hitAt hw h (Nat.sub_le ..)]
  · rename_i h
    simp [show L-(t+1)=0 by omega, prob, show w-s ≠ 0 by omega]

lemma monotoneStep (x y : ℕ → Prop) (w : ℕ) (h0 : y 0 ↔ x 0)
    (hand : ∀ j < w, y j → x (j+1) → y (j+1))
    (hor : ∀ j < w, y (j+1) → y j ∨ x (j+1)) :
    ((∀ j < w, x j → x (j+1)) → ∀ j < w, y j → y (j+1)) ∧
    ((∀ j < w, x (j+1) → x j) → ∀ j < w, y (j+1) → y j) := by
  constructor
  · intro hx
    have haux (j) (hj : j ≤ w) : y j → x j := by
      induction j with
      | zero => exact h0.mp
      | succ j ih =>
        intro hy
        exact (hor j (by omega) hy).elim (fun h => hx j (by omega) (ih (by omega) h)) id
    exact fun j hj hy => hand j hj hy (hx j hj (haux j hj.le hy))
  · intro hx
    have haux (j) (hj : j ≤ w) : x j → y j := by
      induction j with
      | zero => exact h0.mpr
      | succ j ih =>
        intro hh
        exact hand j (by omega) (ih (by omega) (hx j (by omega) hh)) hh
    exact fun j hj hy => (hor j hj hy).elim id (fun h => haux j hj.le (hx j hj h))

lemma noPos (w m : ℕ) (hw : 0 < w) (hm : 0 < m) (z : ℕ → ℤ)
    (hz : z ((2*m)*w) = 0)
    (hfirst : ∀ j < w, |2*z (j+1) - z j| ≤ 1)
    (hmid : ∀ t < 2*m, 0 < t → ∀ j < w,
      |2*z (t*w+(j+1)) - z (t*w+j) - z ((t-1)*w+(w-(j+1)))| ≤ 1)
    (hroot : (∀ j ≤ w, z ((2*m-1)*w+j) ≤ 0) → z 0 ≤ 0) :
    ∀ j ≤ (2*m)*w, z j ≤ 0 := by
  have hd (t : ℕ) (ht : t < 2*m) :
      if t % 2 = 0 then ∀ j < w, 0 < z (t*w+(j+1)) → 0 < z (t*w+j)
      else ∀ j < w, 0 < z (t*w+j) → 0 < z (t*w+(j+1)) := by
    induction t with
    | zero =>
      simp only [Nat.zero_mod, ite_true, Nat.zero_mul, Nat.zero_add]
      intro j hj h
      have := abs_le.mp (hfirst j hj)
      omega
    | succ t ih =>
      let x := fun j => 0 < z (t*w+(w-j))
      let y := fun j => 0 < z ((t+1)*w+j)
      have h0 : y 0 ↔ x 0 := by simp [x, y, Nat.add_mul]
      have H (j) (hj : j < w) := abs_le.mp (hmid (t+1) ht (by omega) j hj)
      have hs := monotoneStep x y w h0 (by intro j hj h1 h2; dsimp [x, y] at *; have := H j hj; simp at this; omega)
        (by intro j hj h; dsimp [x, y] at *; have := H j hj; simp at this; omega)
      have ih' := ih (by omega)
      by_cases ht' : t % 2 = 0
      · rw [if_pos ht'] at ih'
        rw [if_neg (by omega)]
        apply hs.1
        intro j hj h
        dsimp [x] at *
        have hh := ih' (w-(j+1)) (by omega)
        rw [show w-(j+1)+1=w-j by omega] at hh
        exact hh h
      · rw [if_neg ht'] at ih'
        rw [if_pos (by omega)]
        apply hs.2
        intro j hj h
        dsimp [x] at *
        have hh := ih' (w-(j+1)) (by omega)
        rw [show w-(j+1)+1=w-j by omega] at hh
        exact hh h
  have hl := hd (2*m-1) (by omega)
  rw [if_neg (by omega)] at hl
  have hl' (j) (hj : j ≤ w) : z ((2*m-1)*w+j) ≤ 0 := by
    suffices ∀ k ≤ w, z ((2*m-1)*w+(w-k)) ≤ 0 by
      simpa [show w-(w-j)=j by omega] using this (w-j) (by omega)
    intro k hk
    induction k with
    | zero =>
      simp [show (2*m-1)*w+w=(2*m)*w by
        conv_rhs => rw [show 2*m=2*m-1+1 by omega, Nat.add_mul, one_mul], hz]
    | succ k ih =>
      have := hl (w-(k+1)) (by omega)
      rw [show w-(k+1)+1=w-k by omega] at this
      exact le_of_not_gt (fun h => (not_lt_of_ge (ih (by omega))) (this h))
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases h : j = 0
    · simpa [h] using hroot hl'
    · obtain ⟨t,s,ht,hs,he⟩ : ∃ t s, t < 2*m ∧ s < w ∧ t*w+s=j-1 := by
        obtain ⟨ht, hs, he⟩ := representation hw (show j-1 < (2*m)*w by omega)
        exact ⟨(j-1)/w,(j-1)%w,ht,hs,he⟩
      have hj' : t*w+(s+1)=j := by omega
      have hp := ih (j-1) (by omega) (by omega)
      by_cases ht' : t = 0
      · rw [ht', zero_mul, zero_add] at he hj'
        have H := abs_le.mp (hfirst s hs)
        rw [hj', he] at H
        omega
      · have hh := abs_le.mp (hmid t ht (Nat.pos_of_ne_zero ht') s hs)
        have hlt : (t-1)*w+(w-(s+1)) < j := by
          have he' : (t-1)*w+w = t*w := calc
            (t-1)*w+w = (t-1+1)*w := by ring
            _ = t*w := by rw [show t-1+1=t by omega]
          have := Nat.add_le_add_left (Nat.sub_le w (s+1)) ((t-1)*w)
          omega
        have hp' := ih _ hlt (Nat.le_trans hlt.le hj)
        rw [hj', he] at hh
        omega

def row (d : ℕ) (f : ℕ → ℕ) (i j : Fin (d+1)) : ℤ :=
    (if i=j then 2 else 0) - (if i.val+1=j.val then 1 else 0) - (if f i.val=j.val then 1 else 0)

lemma rowDot (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i ≤ d, f i ≤ d)
    (u : ℕ → ℤ) (i : Fin (d+1)) :
    ∑ j, row d f i j * u j.val =
      2*u i.val - (if i.val < d then u (i.val+1) else 0) - u (f i.val) := by
  classical
  have hs (a : ℕ) : (∑ j : Fin (d+1), if a = j.val then u j.val else 0) = if a ≤ d then u a else 0 := by
    split
    · rename_i h
      let j : Fin (d+1) := ⟨a, by omega⟩
      simp only [show a = j.val from rfl, Fin.val_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · rename_i h
      apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by have := j.isLt; omega)]
  simp only [row, sub_mul, ite_mul, zero_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, hs, if_pos (hf _ (by omega : i.val ≤ d)),
    show i.val+1 ≤ d ↔ i.val < d by omega]

lemma colDot (d : ℕ) (f : ℕ → ℕ) (z : Fin (d+1) → ℤ) (j : Fin (d+1)) :
    ∑ i, z i * row d f i j = 2*z j -
      (if h : 0 < j.val then z ⟨j.val-1, by omega⟩ else 0) -
      ∑ i, (if f i.val=j.val then z i else 0) := by
  classical
  have hs : (∑ i : Fin (d+1), if i.val+1=j.val then z i else 0) =
      if h : 0 < j.val then z ⟨j.val-1, by omega⟩ else 0 := by
    split
    · rename_i h
      let i : Fin (d+1) := ⟨j.val-1, by omega⟩
      have he (a : Fin (d+1)) : a.val+1=j.val ↔ a=i := by rw [← Fin.val_inj]; dsimp [i]; omega
      simp [he, i]
    · exact Finset.sum_eq_zero (fun a _ => if_neg (show ¬ a.val+1=j.val by omega))
  simp [row, mul_sub, mul_ite, Finset.sum_sub_distrib, hs, mul_comm]

lemma sumCol (d : ℕ) (f : ℕ → ℕ) (hf : ∀ i ≤ d, f i ≤ d) (z : Fin (d+1) → ℤ) :
    ∑ j, (∑ i, z i * row d f i j) = z (Fin.last d) := by
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have H (i : Fin (d+1)) : ∑ j, row d f i j = if i=Fin.last d then 1 else 0 := by
    have hb : i.val < d ↔ i ≠ Fin.last d := by rw [ne_eq, ← Fin.val_inj]; simp; omega
    simpa using (rowDot d f hf (fun _ => 1) i).trans (by by_cases he : i = Fin.last d <;> simp [hb, he])
  simp [H, mul_ite]

lemma graphKernel (w m : ℕ) (hw : 0 < w) (hm : 0 < m)
    (z : Fin ((2*m)*w+1) → ℤ)
    (hb : ∀ j, |∑ i, z i * row ((2*m)*w) (jump w (2*m)) i j| ≤ 1)
    (hs : ∑ j, (∑ i, z i * row ((2*m)*w) (jump w (2*m)) i j) = 0) : z = 0 := by
  classical
  let d := (2*m)*w
  let f := jump w (2*m)
  have hf (i) (hi : i ≤ d) : f i ≤ d := by
    change jump w (2*m) i ≤ d
    rcases jumpRange hw hi with h | h
    · rw [h]; exact Nat.zero_le _
    · exact h.2
  have aux (z : Fin (d+1) → ℤ) (hb : ∀ j, |∑ i, z i * row d f i j| ≤ 1) (hs : z (Fin.last d) = 0) (i : Fin (d+1)) : z i ≤ 0 := by
    let Z : ℕ → ℤ := fun j => if h : j ≤ d then z ⟨j, by omega⟩ else 0
    have hZ (j : Fin (d+1)) : Z j.val = z j := by simp [Z, show j.val ≤ d by omega]
    have hpp (t : ℕ) (ht : t < 2*m) (k : ℕ) (hk : k < w) :
        |2 * Z (t*w+(k+1)) - Z (t*w+k) - (if t=0 then 0 else Z ((t-1)*w+(w-(k+1))))| ≤ 1 := by
      have h1 : t*w+(k+1) ≤ d := rowBound ht (by omega)
      let j : Fin (d+1) := ⟨t*w+(k+1), by omega⟩
      have hj : 0 < j.val := by dsimp [j]; omega
      have H := hb j
      rw [colDot, dif_pos hj, ← hZ j, ← hZ ⟨j.val-1, by omega⟩] at H
      have hinc (i : Fin (d+1)) : f i.val=j.val ↔ 0 < t ∧ i.val=(t-1)*w+(w-(k+1)) :=
        jumpIncoming hw ht (by omega) (by omega) (by omega : i.val ≤ d)
      have hsum : (∑ i : Fin (d+1), if f i.val=j.val then z i else 0) =
          if t=0 then 0 else Z ((t-1)*w+(w-(k+1))) := by
        by_cases ht' : t=0
        · simp [hinc, ht']
        · have h3 : (t-1)*w+(w-(k+1)) ≤ d := rowBound (by omega : t-1 < 2*m) (Nat.sub_le ..)
          let i₀ : Fin (d+1) := ⟨_, Nat.lt_succ_of_le h3⟩
          have he (i : Fin (d+1)) : f i.val=j.val ↔ i=i₀ := by
            rw [← Fin.val_inj]
            exact (hinc i).trans (and_iff_right (by omega))
          simpa [he, if_neg ht'] using (hZ i₀).symm
      rw [hsum] at H
      simp only [j] at H
      rwa [show t*w+(k+1)-1=t*w+k by omega] at H
    have hr (h : ∀ j ≤ w, Z ((2*m-1)*w+j) ≤ 0) : Z 0 ≤ 0 := by
      have H := hb (0 : Fin (d+1))
      rw [colDot] at H
      have Hsum : (∑ i : Fin (d+1), if f i.val=(0 : Fin (d+1)).val then z i else 0) ≤ 0 := by
        apply Finset.sum_nonpos
        intro i _
        split
        · rename_i hi
          have hl : (2*m-1)*w ≤ i.val := jumpRoot hw hi
          have hu : i.val ≤ (2*m-1)*w+w := by
            rw [← Nat.add_one_mul, show 2*m-1+1=2*m by omega]
            exact Nat.lt_succ_iff.mp i.isLt
          rw [← hZ i, show (i.val : ℕ) = (2*m-1)*w+(i.val-(2*m-1)*w) by omega]
          exact h _ (by omega)
        · rfl
      change Z ((0 : Fin (d+1)).val) ≤ 0
      rw [hZ]
      have hh := (abs_le.mp H).2
      split at hh
      · rename_i hh0
        exact (Nat.lt_irrefl 0 hh0).elim
      · omega
    have hlast := hZ (Fin.last d)
    change Z d = _ at hlast
    rw [← hZ i]
    apply noPos w m hw hm Z (hlast.trans hs)
    · intro j hj
      simpa using hpp 0 (by omega) j hj
    · intro t ht ht' j hj
      simpa [show t ≠ 0 by omega] using hpp t ht j hj
    · exact hr
    · exact Nat.lt_succ_iff.mp i.isLt
  have hs' := (sumCol d f hf z).symm.trans hs
  funext i
  apply le_antisymm (aux z hb hs' i)
  have hh : ∀ j, |∑ i, (-z) i * row d f i j| ≤ 1 := by
    simpa only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, abs_neg] using hb
  exact neg_nonpos.mp (aux (-z) hh (by simp [hs']) i)

lemma eliminate (d : ℕ) (u : Fin (d+1) → ℤ) (row : Fin (d+1) → Fin (d+1) → ℤ)
    (hu0 : u 0 = (2:ℤ)^d)
    (hu : ∀ i : Fin (d+1), 0 < i.val → ∃ k : ℤ, u i = 2^(i.val-1) * (2*k+1))
    (hr : ∀ i : Fin (d+1), 0 < i.val → ∑ j, row i j * u j = 0)
    (hdiag : ∀ i, row i i = 2)
    (hbefore : ∀ i j : Fin (d+1), 0 < j.val → j.val < i.val → row i j = 0)
    (p : Fin (d+1) → ℤ) (hp : ∑ j, p j * u j = 0) :
    ∃ z : Fin (d+1) → ℤ, ∀ j, p j = ∑ i, z i * row i j := by
  classical
  have aux (i : Fin (d+1)) (hi : 0 < i.val) (b : Fin (d+1) → ℤ)
      (hb : ∑ j, b j * u j = 0) (hb0 : ∀ j : Fin (d+1), 0 < j.val → j.val < i.val → b j = 0) :
      2 ∣ b i := by
    have hs : (2:ℤ)^i.val ∣ ∑ j ∈ Finset.univ.erase i, b j * u j := by
      apply Finset.dvd_sum
      intro j hj
      have hjne := Finset.ne_of_mem_erase hj
      rcases Nat.eq_zero_or_pos j.val with h | h
      · have : j = 0 := Fin.ext h
        rw [this, hu0]
        exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : i.val ≤ d)) _
      · by_cases hji : j.val < i.val
        · rw [hb0 j h hji, zero_mul]; exact dvd_zero _
        · obtain ⟨k,hk⟩ := hu j h
          rw [hk, ← mul_assoc]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by
            have : j.val ≠ i.val := fun e => hjne (Fin.ext e)
            omega : i.val ≤ j.val-1)) _) _
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), hb, zero_sub, dvd_neg] at hs
    obtain ⟨k,hk⟩ := hu i hi
    obtain ⟨m,hm⟩ := hs
    have he : i.val = (i.val-1)+1 := by omega
    rw [hk, show (2:ℤ)^i.val = 2^(i.val-1) * 2 by nth_rw 1 [he]; rw [pow_succ]] at hm
    have hcancel : b i * (2*k+1) = 2*m := by
      apply mul_left_cancel₀ (show (2:ℤ)^(i.val-1) ≠ 0 by positivity)
      linear_combination hm
    use m - b i * k
    linear_combination hcancel
  have steps (n : ℕ) (hn : n ≤ d) : ∃ z : Fin (d+1) → ℤ,
      (∑ j, (p j - ∑ i, z i * row i j) * u j) = 0 ∧
      ∀ j : Fin (d+1), 0 < j.val → j.val ≤ n → p j - ∑ i, z i * row i j = 0 := by
    induction n with
    | zero => exact ⟨0, by simpa, by intro j hj hj'; omega⟩
    | succ n ih =>
      obtain ⟨z, hz, hnz⟩ := ih (by omega)
      let i : Fin (d+1) := ⟨n+1, by omega⟩
      let b := fun j => p j - ∑ k, z k * row k j
      obtain ⟨k,hk⟩ := aux i (by dsimp [i]; omega) b hz (by intro j hj hji; exact hnz j hj (by dsimp [i] at hji; omega))
      let z' := fun j => z j + if j = i then k else 0
      have hz' (j) : p j - ∑ l, z' l * row l j = b j - k * row i j := by
        simp [z', b, add_mul, Finset.sum_add_distrib, ite_mul]
        ring
      refine ⟨z', ?_, ?_⟩
      · simp only [hz', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hr i (by dsimp [i]; omega), mul_zero, sub_zero]
        exact hz
      · intro j hj hjn
        rw [hz']
        by_cases hji : j = i
        · subst j; rw [hk, hdiag]; ring
        · have hji' : j.val < i.val := by
            have H : j.val ≠ i.val := fun e => hji (Fin.ext e)
            change j.val ≠ n+1 at H
            change j.val < n+1
            omega
          rw [hbefore i j hj hji', mul_zero, sub_zero]
          exact hnz j hj (by change j.val < n+1 at hji'; omega)
  obtain ⟨z,hz,hz'⟩ := steps d le_rfl
  have hz0 (j : Fin (d+1)) (hj : j ≠ 0) : p j - ∑ i, z i * row i j = 0 :=
    hz' j (Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))) (by omega)
  rw [Finset.sum_eq_single (0 : Fin (d+1)) (by intro j _ hj; rw [hz0 j hj, zero_mul]) (by simp), hu0] at hz
  refine ⟨z, fun j => sub_eq_zero.mp ?_⟩
  by_cases h : j = 0
  · subst j; exact (mul_eq_zero.mp hz).resolve_right (by positivity)
  · exact hz0 j h

lemma dyadic (d : ℕ) (f : ℕ → ℕ) (H : ℕ → ℝ)
    (hd : H d = 1) (hf : ∀ i < d, f i = 0 ∨ i+2 ≤ f i ∧ f i ≤ d)
    (hr : ∀ i < d, 2*H i = H (i+1) + if f i=0 then 0 else H (f i)) :
    ∀ i ≤ d, ∃ a : ℤ, 0 < a ∧ Odd a ∧ (a:ℝ) = 2^(d-i)*H i := by
  suffices aux : ∀ k ≤ d, ∃ a : ℤ, 0 < a ∧ Odd a ∧ (a:ℝ) = 2^k*H (d-k) by
    intro i hi
    simpa [show d-(d-i)=i by omega] using aux (d-i) (by omega)
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | k
    · exact ⟨1, by norm_num, ⟨0, by norm_num⟩, by simp [hd]⟩
    let i := d-(k+1)
    have hi : i < d := by dsimp [i]; omega
    obtain ⟨a,ha,hoa,hea⟩ := ih k (by omega) (by omega)
    have hr' := hr i hi
    rw [show i+1=d-k by dsimp [i]; omega] at hr'
    change ∃ b : ℤ, 0 < b ∧ Odd b ∧ (b:ℝ) = 2^(k+1)*H i
    rcases hf i hi with h | ⟨h₁,h₂⟩
    · refine ⟨a,ha,hoa,?_⟩
      simp [h] at hr'
      rw [hea, pow_succ, mul_assoc, hr']
    · rw [if_neg (by omega)] at hr'
      let l := d - f i
      have hl : l < k := by dsimp [l, i] at *; omega
      obtain ⟨b,hb,_,heb⟩ := ih l (by omega) (by omega)
      have he : d-l=f i := by dsimp [l]; omega
      rw [he] at heb
      have hkl : k = (k-l-1)+1+l := by omega
      refine ⟨a+2^((k-l-1)+1)*b, by positivity, ?_, ?_⟩
      · obtain ⟨s,hs⟩ := hoa
        use s + 2^(k-l-1)*b
        rw [hs, pow_succ]; ring
      · push_cast
        rw [hea, heb, show (2:ℝ)^(k+1) = 2^k*2 by rw [pow_succ], mul_assoc, hr', mul_add]
        have hp : (2:ℝ)^k = 2^((k-l-1)+1)*2^l := by nth_rw 1 [hkl]; rw [pow_add]
        rw [← mul_assoc, ← hp]

lemma makeWeights (d : ℕ) (hd : 0 < d) (f : ℕ → ℕ) (H : ℕ → ℝ)
    (hD : H d = 1) (hFd : f d = 0)
    (hf : ∀ i < d, f i = 0 ∨ i+2 ≤ f i ∧ f i ≤ d)
    (hr : ∀ i < d, 2*H i = H (i+1) + if f i=0 then 0 else H (f i)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) = 2^d*H 0 ∧ ∃ u : ℕ → ℤ,
      u 0 = 2^d ∧ (∀ i, 0 < i → i ≤ d → ∃ k : ℤ, u i = 2^(i-1) * (2*k+1)) ∧
      ∀ i ≤ d, 2*u i - (if i < d then u (i+1) else 0) - u (f i) = if i=0 then (q:ℤ) else 0 := by
  classical
  have hv := dyadic d f H hD hf hr
  let a := (hv 0 (by omega)).choose
  let q := a.toNat
  have hqa : (q:ℤ) = a := Int.toNat_of_nonneg (hv 0 (by omega)).choose_spec.1.le
  have hq : 0 < q := by have := (hv 0 (by omega)).choose_spec.1; omega
  have hq' : (q:ℝ) = 2^d*H 0 := by exact_mod_cast (show ((q:ℤ):ℝ) = _ by rw [hqa]; simpa [a] using (hv 0 (by omega)).choose_spec.2.2)
  let u : ℕ → ℤ := fun i => if h : 0 < i ∧ i ≤ d then 2^d - 2^(i-1)*(hv i h.2).choose else 2^d
  have hu0 : u 0 = 2^d := by simp [u]
  have hu (i : ℕ) (hi : 0 < i) (hi' : i ≤ d) : (u i : ℝ) = 2^d - 2^(d-1)*H i := by
    simp only [u, dif_pos (show 0 < i ∧ i ≤ d from ⟨hi, hi'⟩), Int.cast_sub, Int.cast_pow, Int.cast_ofNat, Int.cast_mul, (hv i hi').choose_spec.2.2, ← mul_assoc, ← pow_add]
    rw [show i-1+(d-i)=d-1 by omega]
  have hzero (j : ℕ) (hj : j ≤ d) : (u j : ℝ) = 2^d - 2^(d-1)*(if j=0 then 0 else H j) := by
    rcases Nat.eq_zero_or_pos j with h | h
    · simp [h, hu0]
    · simpa [h.ne'] using hu j h hj
  have hpow : (2:ℝ)^d = 2 * 2^(d-1) := by nth_rw 1 [show d=d-1+1 by omega]; rw [pow_succ]; ring
  refine ⟨q,hq,hq',u,hu0,?_,?_⟩
  · intro i hi hi'
    obtain ⟨k,hk⟩ := (hv i hi').choose_spec.2.1
    refine ⟨(2:ℤ)^(d-i)-k-1,?_⟩
    simp only [u, dif_pos (show 0 < i ∧ i ≤ d from ⟨hi,hi'⟩), hk]
    have he : (2:ℤ)^d = 2^(i-1)*(2^((d-i)+1)) := by
      rw [← pow_add, show i-1+(d-i+1)=d by omega]
    rw [he, pow_succ]; ring
  · intro i hi
    suffices he : ((2*u i - (if i<d then u (i+1) else 0) - u (f i) : ℤ):ℝ) =
        ((if i=0 then (q:ℤ) else 0 : ℤ):ℝ) by exact_mod_cast he
    rcases hi.eq_or_lt with h | h
    · subst i
      simp [hFd, hu0, hu d hd le_rfl, hD, show d ≠ 0 by omega]
      linarith
    · have hfj : f i ≤ d := (hf i h).elim (by omega) (fun hh => hh.2)
      rw [if_pos h]
      push_cast
      rw [hzero i hi, hu (i+1) (by omega) (by omega), hzero (f i) hfj, hq']
      have hh : 2^(d-1)*(2*H i) = 2^(d-1)*(H (i+1) + if f i=0 then 0 else H (f i)) := by rw [hr i h]
      by_cases hz : i=0
      · subst i
        simp only [if_true, mul_zero]
        rw [hpow]
        nlinarith only [hh]
      · simp only [if_neg hz]
        nlinarith only [hh]

lemma modular (d q : ℕ) (hq : 0 < q) (f : ℕ → ℕ) (u : ℕ → ℤ)
    (hs : ∀ i : Fin (d+1), ∑ j : Fin (d+1), row d f i j * u j.val = if i=0 then (q:ℤ) else 0)
    (hel : ∀ p : Fin (d+1) → ℤ, (∑ j, p j * u j.val) = 0 →
      ∃ z : Fin (d+1) → ℤ, ∀ j, p j = ∑ i, z i * row d f i j)
    (kernel : ∀ z : Fin (d+1) → ℤ, (∀ j, |∑ i, z i * row d f i j| ≤ 1) →
      (∑ j, (∑ i, z i * row d f i j)) = 0 → z = 0) :
    ∃ c : Fin (d+1) → ℤ, (∀ i, 0 ≤ c i ∧ c i < q) ∧
      ∀ p : Fin (d+1) → ℤ, (∀ i, |p i| ≤ 1) → (∑ i, p i) = 0 → (q:ℤ) ∣ (∑ i, p i*c i) → p = 0 := by
  let c := fun i : Fin (d+1) => u i.val % (q:ℤ)
  have hqi : 0 < (q:ℤ) := by exact_mod_cast hq
  refine ⟨c, fun i => ⟨Int.emod_nonneg _ hqi.ne', Int.emod_lt_of_pos _ hqi⟩, ?_⟩
  intro p hp hp0 hdiv
  have hdiff : (q:ℤ) ∣ ∑ i, p i * (u i.val - c i) := by
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_right Int.dvd_self_sub_emod _
  simp only [mul_sub, Finset.sum_sub_distrib] at hdiff
  have htot : (q:ℤ) ∣ ∑ i, p i * u i.val := by simpa only [sub_add_cancel] using dvd_add hdiff hdiv
  obtain ⟨k,hk⟩ := htot
  let p' := fun j => p j - k*row d f 0 j
  have hz' : ∑ j, p' j * u j.val = 0 := by
    simp only [p', sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, if_true, hk]
    ring
  obtain ⟨z,hz⟩ := hel p' hz'
  let z' : Fin (d+1) → ℤ := fun i => z i + if i=0 then k else 0
  have he (j) : p j = ∑ i, z' i * row d f i j := by
    simp [z',add_mul,ite_mul,Finset.sum_add_distrib,← hz,p']
  have hh := kernel z' (by simpa only [← he] using hp) (by simpa only [← he] using hp0)
  funext j
  simp [he j, hh]

lemma examples (w : ℕ) (hw : 0 < w) : ∃ n : ℕ, 0 < n ∧ ∃ S : Finset ℕ,
    S ⊆ Finset.Icc 1 n ∧ HasDistinctSubsetSums S ∧ (n : ℝ) / 2^S.card ≤ 3 / ((w:ℝ)+2) := by
  obtain ⟨m,hm,hsmall⟩ := probSmall w
  let L := 2*m
  let d := L*w
  let f := jump w L
  have hd : 0 < d := by dsimp [d,L]; positivity
  have h0 (i) (hi : i ≤ d) : f i = 0 ∨ i+2 ≤ f i ∧ f i ≤ d := jumpRange hw hi
  have hf (i) (hi : i ≤ d) : f i ≤ d := (h0 i hi).elim (by omega) (fun h => h.2)
  have hFd : f d = 0 := by dsimp [f,d]; rw [show L*w = L*w+0 by simp, jumpAt hw]; simp
  have hD : hit w L d = 1 := by
    dsimp [d, hit]
    have h := divmod (t := L) (s := 0) hw
    simpa [prob] using (show prob w (L-(L*w+0)/w) ((L*w+0)%w) = 1 by rw [h.1,h.2,Nat.sub_self]; simp [prob])
  obtain ⟨q,hq,hq',u,hu0,hu,hr⟩ := makeWeights d hd f (hit w L) hD hFd
    (fun i hi => h0 i hi.le) (fun i hi => hitRec hw hi)
  have hs (i : Fin (d+1)) : ∑ j : Fin (d+1), row d f i j * u j.val = if i=0 then (q:ℤ) else 0 := by
    rw [rowDot d f hf, hr i.val (by omega)]
    by_cases h : i=0
    · subst i; rfl
    · rw [if_neg (show i.val ≠ 0 from fun h0 => h (Fin.ext h0)), if_neg h]
  have hel := eliminate d (fun i : Fin (d+1) => u i.val) (row d f) hu0
    (fun i hi => hu i.val hi (by omega)) (fun i hi => by
      rw [hs, if_neg (by intro h; subst i; simp at hi)])
    (fun i => by
      have hne : f i.val ≠ i.val := (h0 i.val (by omega)).elim (by
        intro h e
        have hval : i.val=0 := e.symm.trans h
        have hp : 0 < f 0 := by
          simp [f, jump, L, show 1 < 2*m by omega]
          positivity
        rw [hval] at h
        omega) (by omega)
      simp [row, hne])
    (fun i j hj hji => by
      have hneq : i ≠ j := by intro h; subst j; omega
      have hne : f i.val ≠ j.val := (h0 i.val (by omega)).elim (by omega) (by omega)
      simp [row, hneq, hne, show i.val+1 ≠ j.val by omega])
  obtain ⟨c,hc,hrel⟩ := modular d q hq f u hs hel (graphKernel w m hw hm)
  obtain ⟨n,hn,S,hS,hDS,hN⟩ := transfer (d+1) q hq c hc hrel
  refine ⟨n,hn,S,hS,hDS,hN.trans ?_⟩
  rw [hq', pow_succ]
  have H : 2 * ((2:ℝ)^d * hit w L 0 / (2^d*2)) = hit w L 0 := by field_simp
  rw [H]
  simpa [hit, L] using hsmall

end DistinctConstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_opg_sets_with_distinct_subset_sums.main) := by
  rintro ⟨c,h⟩
  let Q := Real.exp (c * Real.log 2)
  have hQ : 0 < Q := Real.exp_pos _
  obtain ⟨w,hw⟩ := exists_nat_gt (3*Q)
  have hw' : 0 < w := by exact_mod_cast (show 0 < (w:ℝ) by linarith)
  obtain ⟨n,hn,S,hS,hD,hR⟩ := DistinctConstruction.examples w hw'
  have hpow : 0 < (2:ℝ)^S.card := by positivity
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have H := h n S hS hD
  have H' : (S.card:ℝ) * Real.log 2 ≤ Real.log n + c*Real.log 2 := by
    have hh := (le_div_iff₀ hlog).mp (show (S.card:ℝ)-c ≤ Real.log n / Real.log 2 by linarith)
    linarith [show ((S.card:ℝ)-c)*Real.log 2 = (S.card:ℝ)*Real.log 2-c*Real.log 2 by ring]
  have HL : Real.log ((2:ℝ)^S.card) ≤ Real.log ((n:ℝ)*Q) := by
    rw [Real.log_pow, Real.log_mul hN.ne' hQ.ne', show Real.log Q = c * Real.log 2 by exact Real.log_exp _]
    exact H'
  have Hle := (Real.log_le_log_iff hpow (mul_pos hN hQ)).mp HL
  have hr : (n:ℝ) / 2^S.card < 1/Q := hR.trans_lt (by
    apply (div_lt_div_iff₀ (by positivity : 0 < (w:ℝ)+2) hQ).mpr
    linarith)
  have hx := (div_lt_iff₀ hpow).mp hr
  have hy := (lt_div_iff₀ hQ).mp (show (n:ℝ) < (2:ℝ)^S.card / Q by simpa [div_eq_mul_inv, mul_comm] using hx)
  exact (not_lt_of_ge Hle) hy