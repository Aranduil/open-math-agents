import OMAReductions.R_mo_85863_R1_H2_R1_H2_R1

/-!
# Positivity in the next band of Zudilin's polynomial

Source https://mathoverflow.net/questions/85863.
The signed expansion and the first range of pair insertions are due
to @PythonProgrammer77, building on @masmt555 and @Valdemar1703.

The main comparison uses integral restrictions of graded diagonal
tensors. In each degree a Gaussian rectangle has a basis of partitions,
and the diagonal tensor on those labels has that degree's coefficient
as its rank. Disjoint unions and pairs of labels encode sums and
products. An injection selects the same coordinates on both legs, the
unit-distance matrix case of simultaneous arithmetic tensor comparison.
We prove the resulting coefficient inequalities directly in the kernel.

For each negative summand (a,p) we reserve the positive summand (a,p+2).
Below the second overflow threshold a marker separates two ways in which
a part can be too large. Above it, split off the entries below W-1,
where W = n-2a-2p-2. Only b = 0,1,2,3 large entries need be considered.
A separate finite-difference argument handles bounded n and unbounded k.
-/


namespace Zudilin.High
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
  OMA.R_mo_85863_R1_H2_R1_H2_R1

noncomputable def rect (h w : ℕ) : ℤ[X] := qbinom (w+h) h

/- Compare the two or three large parts left after removing the common
small-part factor. Only degrees through ten can contribute here.
The following scalar recursions are q-Pascal and convolution. -/
def entry : ℕ → ℕ → ℕ → ℕ
  | _, 0, i => if i = 0 then 1 else 0
  | 0, _ + 1, _ => 0
  | n + 1, h + 1, i => entry n h i +
      if h + 1 ≤ i then entry n (h+1) (i-(h+1)) else 0

lemma coeff_entry (n h i : ℕ) : (qbinom n h).coeff i = (entry n h i : ℤ) := by
  induction n generalizing h i with
  | zero =>
    cases h with
    | zero => simp [qbinom, entry, coeff_one]
    | succ h => simp [qbinom, entry]
  | succ n ih =>
    cases h with
    | zero => simp [qbinom, entry, coeff_one]
    | succ h =>
      rw [qbinom, coeff_add, coeff_X_pow_mul', entry, Nat.cast_add, ih]
      split <;> simp only [ih, Nat.cast_zero]

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => total f t + f t

lemma total_eq (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℤ) = ∑ j ∈ range n, (f j : ℤ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [sum_range_succ, total, Nat.cast_add, ih]

def conv (f g : ℕ → ℕ) (i : ℕ) := total (fun j => f j * g (i-j)) (i+1)

lemma coeff_conv {P Q : ℤ[X]} {f g : ℕ → ℕ}
    (p : ∀ i, P.coeff i = (f i : ℤ)) (q : ∀ i, Q.coeff i = (g i : ℤ)) (i : ℕ) :
    (P*Q).coeff i = (conv f g i : ℤ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, conv, total_eq]
  simp only [p, q, Nat.cast_mul]

def lo (b h k i : ℕ) :=
  if 2 ≤ i then conv (conv (entry k 1) (entry (8+b) b)) (entry (8+h) h) (i-2)
  else 0

def hi (b h w i : ℕ) := conv (entry (6+(b+2)) (b+2)) (entry (w+h) h) i

lemma lo_eq (b h k i : ℕ) :
    (X^2 * qbinom k 1 * rect b 8 * rect h 8).coeff i = (lo b h k i : ℤ) := by
  rw [mul_assoc (X^2) (qbinom k 1), mul_assoc, coeff_X_pow_mul', lo]
  split
  · exact coeff_conv (coeff_conv (coeff_entry _ _) (coeff_entry _ _)) (coeff_entry _ _) _
  · exact (Nat.cast_zero).symm

lemma hi_eq (b h w i : ℕ) :
    (rect (b+2) 6 * rect h w).coeff i = (hi b h w i : ℤ) :=
  coeff_conv (coeff_entry _ _) (coeff_entry _ _) _

def table (b u k h w : ℕ) : ℕ → Prop
  | 0 => lo b u k 0 ≤ hi b h w 0
  | i+1 => table b u k h w i ∧ lo b u k (i+1) ≤ hi b h w (i+1)

instance (b u k h w i : ℕ) : Decidable (table b u k h w i) := by
  induction i with
  | zero => rw [table]; infer_instance
  | succ i ih => rw [table]; exact @instDecidableAnd _ _ ih inferInstance

lemma table.le {b u k h w n : ℕ} (f : table b u k h w n) (i : ℕ) (h' : i ≤ n) :
    lo b u k i ≤ hi b h w i := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact f
  | succ n ih =>
    rw [table] at f
    rcases Nat.eq_or_lt_of_le h' with e|lt
    · exact e.symm ▸ f.2
    exact ih f.1 (by omega)


def Below (n : ℕ) (f g : ℤ[X]) : Prop :=
  ∀ i, i ≤ n → f.coeff i ≤ g.coeff i

lemma Below.trans {n : ℕ} {f g u : ℤ[X]} (a : Below n f g) (b : Below n g u) :
    Below n f u := fun i h => (a i h).trans (b i h)

lemma Below.mul {n : ℕ} {f g u v : ℤ[X]} (a : Below n f g) (b : Below n u v)
    (pg : ∀ i, 0 ≤ g.coeff i) (pu : ∀ i, 0 ≤ u.coeff i) : Below n (f*u) (g*v) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine sum_le_sum fun z hz => ?_
  have h : z.1+z.2=i := HasAntidiagonal.mem_antidiagonal.mp hz
  exact mul_le_mul (a _ (by omega : z.1 ≤ n)) (b _ (by omega : z.2 ≤ n)) (pu _) (pg _)

lemma Below.shift {f g : ℤ[X]} (a : Below 8 f g) : Below 10 (X^2*f) (X^2*g) := by
  intro i hi
  rw [coeff_X_pow_mul', coeff_X_pow_mul']
  split
  · exact a _ (by omega)
  · exact le_rfl

lemma swap (m l : ℕ) : rect m l = rect l m := by
  unfold rect
  rw [Nat.add_comm m l, ← gaussian_complement (n:=l+m) (a:=m) (by omega),
    Nat.add_sub_cancel]

lemma wider {n m v w : ℕ} (h : v ≤ w ∨ n ≤ w) : Below n (rect m v) (rect m w) := by
  intro i hi
  by_cases e : v ≤ w
  · simpa only [rect, coeff_sub, sub_nonneg] using increase v w m e i
  · unfold rect
    rw [Nat.add_comm v m, Nat.add_comm w m,
      stable_rect m v i (by omega), stable_rect m w i (by omega)]

lemma larger {n h w h' w' : ℕ} (hu : h ≤ h' ∨ n ≤ h') (hw : w ≤ w' ∨ n ≤ w') :
    Below n (rect h w) (rect h' w') := by
  refine Below.trans (g:=rect h w') (wider hw) ?_
  rw [swap h w', swap h' w']
  exact wider hu

lemma corners {b i M H w k n u K h v : ℕ} (pi : i ≤ 10) (pm : 6 ≤ M) (pk : 0 < k)
    (hp : i ≤ n) (uc : H ≤ u ∨ 8 ≤ u) (kc : k ≤ K ∨ 9 ≤ K)
    (hl : h ≤ H) (vl : v ≤ w) (cert : table b u K h v n) :
    (X^2 * qbinom k 1 * rect b (M+1) * rect H (w+1)).coeff i ≤
      (rect (b+2) M * rect H w).coeff i := by
  have step : Below 8 (qbinom k 1) (qbinom K 1) := by
    rcases k with _ | k
    · omega
    rcases K with _ | K
    · omega
    exact wider (m:=1) (v:=k) (w:=K) (by omega)
  have A := step.mul (wider (m:=b) (v:=M+1) (w:=8) (Or.inr le_rfl)) (pos_q _ _) (pos_q _ _)
  have B := A.mul (larger (w:=w+1) (w':=8) uc (Or.inr le_rfl))
    (pos_mul (pos_q _ _) (pos_q _ _)) (pos_q _ _)
  have C := (wider (m:=b+2) (n:=10) (Or.inl pm)).mul
    (larger (Or.inl hl) (Or.inl vl)) (pos_q _ _) (pos_q _ _)
  rw [mul_assoc (X^2) (qbinom k 1), mul_assoc (X^2)]
  refine le_trans (B.shift _ pi) (le_trans ?_ (C _ pi))
  have t : (lo b u K i : ℤ) ≤ (hi b h v i : ℤ) := by exact_mod_cast cert.le i hp
  rw [← lo_eq, ← hi_eq, mul_assoc (X^2) (qbinom K 1), mul_assoc (X^2)] at t
  exact t

lemma test21 : table 2 1 1 1 3 10 := by decide +kernel
lemma test22 : table 2 2 2 2 3 10 := by decide +kernel
lemma test23 : table 2 3 3 3 4 10 := by decide +kernel
lemma test24 : table 2 4 4 4 4 10 := by decide +kernel
lemma test25 : table 2 5 5 5 4 10 := by decide +kernel
lemma test26 : table 2 8 9 6 4 10 := by decide +kernel
lemma test31 : table 3 1 1 1 3 7 := by decide +kernel
lemma test32 : table 3 2 2 2 3 7 := by decide +kernel

lemma compact {b i M H w k : ℕ} (pm : 6 ≤ M) (pk : 0 < k) (ph : k ≤ H) (pw : 3 ≤ w)
    (z : (b = 2 ∧ i ≤ 10 ∧ (H ≤ 2 ∨ 4 ≤ w)) ∨ (b = 3 ∧ i ≤ 7 ∧ H ≤ 2)) :
    (X^2 * qbinom k 1 * rect b (M+1) * rect H (w+1)).coeff i ≤
      (rect (b+2) M * rect H w).coeff i := by
  rcases z with ⟨rfl, pi, h⟩ | ⟨rfl, pi, hh⟩
  · by_cases h1 : H = 1
    · exact corners pi pm pk pi (by omega) (by omega) (by omega) pw test21
    by_cases h2 : H = 2
    · exact corners pi pm pk pi (by omega) (by omega) (by omega) pw test22
    have w4 : 4 ≤ w := by omega
    by_cases h3 : H = 3
    · exact corners pi pm pk pi (by omega) (by omega) (by omega) w4 test23
    by_cases h4 : H = 4
    · exact corners pi pm pk pi (by omega) (by omega) (by omega) w4 test24
    by_cases h5 : H = 5
    · exact corners pi pm pk pi (by omega) (by omega) (by omega) w4 test25
    exact corners pi pm pk pi (by omega) (by omega) (by omega) w4 test26
  · by_cases h1 : H = 1
    · exact corners (by omega) pm pk pi (by omega) (by omega) (by omega) pw test31
    exact corners (by omega) pm pk pi (by omega) (by omega) (by omega) pw test32

theorem pairs (a p k b W i : ℕ) (ha : a ≤ 1) (hp : 2 ≤ p) (hp' : p ≤ 3)
    (hk : 0 < k) (hb : 2 ≤ b) (hb' : b ≤ p) (hw : 1 ≤ W) (hn : 8 ≤ W+2*a+2*p+2)
    (hd : 2*a*(a+2*k)+p*(p+2*(a+k)) ≤ 4*(a+p)+2+4*k)
    (hi : i+b*(W-1)+(2*a*(a+2*k)+p*(p+2*(a+k))) ≤ 2*W+4*(a+p)+4+4*k) :
    (X^2 * qbinom k 1 * rect b (3*k+2*a+p+1+1) * rect (a+k) (W+p+1)).coeff i ≤
      (rect (b+2) (3*k+2*a+p+1) * rect (a+k) (W+p)).coeff i := by
  apply compact (by omega) hk (by omega) (by omega)
  have h : b = 2 ∨ b = 3 := by omega
  have q : p = 2 ∨ p = 3 := by omega
  have r : a = 0 ∨ a = 1 := by omega
  rcases h with rfl|rfl <;> rcases q with rfl|rfl <;> rcases r with rfl|rfl <;>
    norm_num at hd hi ⊢ <;> omega

end Zudilin.High



namespace Zudilin
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
  OMA.R_mo_85863_R1_H2_R1_H2_R1

namespace Shelf

noncomputable def shelfBox (w p : ℕ) : ℤ[X] := qbinom (w+p) p

noncomputable def tail (w : ℕ) : ℕ → ℤ[X]
| 0 => 0
| p+1 => shelfBox w p

theorem pbox (w p : ℕ) : ∀ i, 0 ≤ (shelfBox w p).coeff i := pos_q _ _
theorem ptail (w p : ℕ) : ∀ i, 0 ≤ (tail w p).coeff i := by
  cases p with
  | zero => exact pos_zero
  | succ => exact pbox _ _

theorem expand (w p : ℕ) :
    shelfBox w (p+1) = ∑ j ∈ range (w+1), X^j * shelfBox j p := by
  induction w with
  | zero => simp [shelfBox, OMA.R_mo_85863_R1.diag]
  | succ w ih =>
    rw [sum_range_succ, ← ih]
    exact grow w p

theorem seg (k : ℕ) : qbinom k 1 = ∑ j ∈ range k, (X:ℤ[X])^j := by
  cases k with
  | zero => simp [qbinom]
  | succ k => simpa [shelfBox, qbinom] using expand k 0

theorem step (w p : ℕ) : shelfBox (w+1) p = shelfBox w p + X^(w+1) * tail (w+1) p := by
  cases p with
  | zero => simp [shelfBox,tail,qbinom]
  | succ p => exact grow w p

theorem spread (w L p : ℕ) : shelfBox (w+L) p =
    shelfBox w p + ∑ d ∈ range L, X^(w+d+1) * tail (w+d+1) p := by
  induction L with
  | zero => simp
  | succ L ih => rw [← Nat.add_assoc,step,ih,sum_range_succ,add_assoc]

def pairs (H : ℕ) : Finset (ℕ × ℕ) :=
  ((range (H+1)) ×ˢ (range (H+1))).filter (fun z => z.1 ≤ z.2)

theorem mpair (H x y : ℕ) : (x,y) ∈ pairs H ↔ x ≤ y ∧ y ≤ H := by
  simp [pairs]; omega

theorem both (H p : ℕ) : shelfBox H (p+2) =
    ∑ z ∈ pairs H, X^(z.1+z.2) * shelfBox z.1 p := by
  rw [expand]
  have sw : (∑ z ∈ pairs H, (X:ℤ[X])^(z.1+z.2) * shelfBox z.1 p) =
      (∑ z ∈ ((range (H+1)).sigma fun y => range (y+1)), (X:ℤ[X])^(z.2+z.1) * shelfBox z.2 p) := by
    symm
    refine sum_bij' (fun z _ => (z.2,z.1)) (fun z _ => ⟨z.2,z.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x,y⟩ h
      simp only [mem_sigma, mem_range] at h
      rw [mpair]
      dsimp only at *
      omega
    · rintro ⟨x,y⟩ h
      rw [mpair] at h
      simp only [mem_sigma, mem_range]
      omega
    · rintro ⟨x,y⟩ _; rfl
    · rintro ⟨x,y⟩ _; rfl
    · intros; rfl
  rw [sw,sum_sigma]
  refine sum_congr rfl fun y _ => ?_
  rw [expand,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← pow_add, Nat.add_comm y x]

theorem allot {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β} (f : β → ℤ)
    (hf : ∀ b, 0 ≤ f b) (g : α → β) (gt : ∀ a ∈ s, g a ∈ t)
    (gi : ∀ a ∈ s, ∀ b ∈ s, g a = g b → a = b) :
    (∑ a ∈ s, f (g a)) ≤ ∑ b ∈ t, f b := by
  rw [← sum_image (show Set.InjOn g ↑s from gi)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr gt) (fun b _ _ => hf _)

-- An old part w+d+1 above the cutoff is replaced by three sorted parts.
-- The Boolean records whether the third largest is w-1 or w.
def mark (w k L : ℕ) (z : ℕ × ℕ) : (ℕ × ℕ) × Bool :=
  if z.2 = L then ((w+k+1,w+(L-k)+z.1),false)
  else if z.1 ≤ z.2 then ((w+z.1+1,w+z.2+1),true)
  else ((w+z.2+1,w+z.1),false)

noncomputable def err (w p : ℕ) (z : (ℕ × ℕ) × Bool) : ℤ[X] :=
  if w < z.1.1 then X^(z.1.1+z.1.2+(if z.2 then w-1 else w)) * tail (w-1) p
  else 0

theorem good (w k L : ℕ) (hL : 3*k ≤ L) (j d : ℕ) (hj : j < k) (hd : d ≤ L) :
    mark w k L (j,d) ∈ pairs (w+L) ×ˢ (univ : Finset Bool) := by
  simp only [mark, mem_product, mem_univ, and_true]
  split_ifs <;> rw [mpair] <;> omega

theorem unique (w k L : ℕ) :
    ∀ a ∈ range k ×ˢ range (L+1), ∀ b ∈ range k ×ˢ range (L+1),
    mark w k L a = mark w k L b → a = b := by
  rintro ⟨j,d⟩ ha ⟨j',d'⟩ hb h
  simp only [mem_product,mem_range] at ha hb
  simp only [mark] at h
  split_ifs at h <;> simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false] at h
    <;> simp only [Prod.mk.injEq] <;> omega

theorem code (w k L p j d : ℕ) (hw : 2 ≤ w) (hL : 3*k ≤ L) :
    err w p (mark w k L (j,d)) = X^(3*w+1+j+d) * tail (w-1) p := by
  simp only [mark]
  split_ifs with h h'
  all_goals
    simp only [err, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> first | omega | (congr 2; omega)

end Shelf
end Zudilin

namespace Zudilin.Shelf
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
  OMA.R_mo_85863_R1_H2_R1_H2_R1

noncomputable def slots (_w p : ℕ) (z : ℕ × ℕ) (u v : ℕ) : ℤ[X] :=
  if z.1 = u then X^(z.1+z.2) * shelfBox v p else 0

theorem reserve (w k L p u v : ℕ) (hu : u + k ≤ w + L + 1) (i : ℕ) :
    (X^(2*u) * qbinom k 1 * shelfBox v p).coeff i ≤
    ∑ z ∈ pairs (w+L), (slots w p z u v).coeff i := by
  have h := allot (t := pairs (w+L)) (s := range k) (fun z => (slots w p z u v).coeff i)
    (fun z => by unfold slots; split; exact pos_mul (pos_x _) (pbox _ _) _; exact pos_zero _)
    (fun j => (u,u+j)) (fun j hj => by rw [mpair]; have := mem_range.mp hj; omega)
    (fun j _ l _ e => Nat.add_left_cancel (congrArg Prod.snd e))
  rw [seg, mul_sum,sum_mul,finsetSum_coeff]
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun j _ => ?_
  simp only [slots, ↓reduceIte, ← pow_add]
  rw [show 2*u+j = u+(u+j) by omega]

theorem salvage (w k L p : ℕ) (hw : 2 ≤ w) (hL : 3*k ≤ L) (i : ℕ) :
    (X^(3*w+1) * qbinom k 1 * qbinom (L+1) 1 * tail (w-1) p).coeff i ≤
    ∑ z ∈ pairs (w+L) ×ˢ (univ : Finset Bool), (err w p z).coeff i := by
  have h := allot (t := pairs (w+L) ×ˢ (univ : Finset Bool))
    (s := range k ×ˢ range (L+1)) (fun z => (err w p z).coeff i)
    (fun z => by unfold err; split; exact pos_mul (pos_x _) (ptail _ _) _; exact pos_zero _)
    (mark w k L) (by
      rintro ⟨j,d⟩ hm
      simp only [mem_product,mem_range] at hm
      exact good w k L hL j d hm.1 (Nat.lt_succ_iff.mp hm.2)) (unique w k L)
  rw [seg k, mul_sum,sum_mul,sum_mul,finsetSum_coeff]
  refine le_trans (le_of_eq ?_) h
  rw [sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [seg (L+1),mul_sum,sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun d _ => ?_
  rw [code _ _ _ _ _ _ hw hL, ← pow_add, ← pow_add]

theorem twoSlots (w p : ℕ) (hw : 2 ≤ w) (z : ℕ × ℕ) (i : ℕ) :
    (slots w p z w w).coeff i + (slots w p z (w+1) (w-2)).coeff i +
      (∑ c : Bool, (err w p (z,c)).coeff i) ≤ (X^(z.1+z.2)*shelfBox z.1 p).coeff i := by
  rw [Fintype.sum_bool]
  by_cases g : w < z.1
  · have m : (X^(z.1+z.2)*shelfBox w p).coeff i ≤ (X^(z.1+z.2)*shelfBox z.1 p).coeff i := by
      have h := pos_mul (pos_x (z.1+z.2)) (increase w z.1 p g.le) i
      rw [mul_sub,coeff_sub,sub_nonneg] at h
      exact h
    refine le_trans ?_ m
    have decomp : shelfBox w p = shelfBox (w-2) p + X^(w-1) * tail (w-1) p + X^w * tail w p := by
      have a := step (w-1) p
      have b := step (w-2) p
      rw [show w-1+1=w by omega] at a
      rw [show w-2+1=w-1 by omega] at b
      rw [a,b]
    rw [decomp, mul_add, mul_add, coeff_add, coeff_add]
    simp only [slots, if_neg (ne_of_gt g), err, if_pos g, Bool.false_eq_true, ↓reduceIte, coeff_zero,
      zero_add, ← mul_assoc, ← pow_add]
    have last : (X^(z.1+z.2+w) * tail (w-1) p).coeff i ≤
        (X^(z.1+z.2+w) * tail w p).coeff i := by
      cases p with
      | zero => exact le_rfl
      | succ p =>
        have h := pos_mul (pos_x (z.1+z.2+w)) (increase (w-1) w p (by omega)) i
        rw [mul_sub,coeff_sub,sub_nonneg] at h
        exact h
    have fst := pos_mul (pos_x (z.1+z.2)) (pbox (w-2) p) i
    split <;> try rw [coeff_zero]
    all_goals linarith
  · simp only [slots, if_neg (show z.1 ≠ w+1 by omega), err, if_neg g, coeff_zero, add_zero]
    split
    · next e => rw [e]
    · exact pos_mul (pos_x _) (pbox _ _) i

-- The untouched class takes second largest w. A first-rectangle overflow
-- takes w+1 with third largest at most w-2. Larger third parts are
-- reserved for the marked class, which makes the projections disjoint.
theorem shelf (w k L p : ℕ) (hw : 2 ≤ w) (hL : 3*k ≤ L) (i : ℕ) :
    0 ≤ (shelfBox (w+L) (p+2) -
       (X^(2*w) * qbinom k 1 * shelfBox w p +
        X^(2*w+2) * qbinom k 1 * shelfBox (w-2) p +
        X^(3*w+1) * qbinom k 1 * qbinom (L+1) 1 * tail (w-1) p)).coeff i := by
  rw [both, coeff_sub,sub_nonneg,coeff_add,coeff_add,finsetSum_coeff,
    show 2*w+2=2*(w+1) by omega]
  have h := add_le_add (add_le_add
    (reserve w k L p w w (by omega) i)
    (reserve w k L p (w+1) (w-2) (by omega) i))
    (salvage w k L p hw hL i)
  rw [sum_product, ← sum_add_distrib, ← sum_add_distrib] at h
  exact h.trans (sum_le_sum fun z _ => twoSlots w p hw z i)

end Zudilin.Shelf

namespace Zudilin.Shelf
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
  OMA.R_mo_85863_R1_H2_R1_H2_R1

theorem clip (f : ℤ[X]) (s m l v i : ℕ) (hl : i ≤ s+l) (hv : i ≤ s+v) :
    (X^s * (f * shelfBox l m)).coeff i = (X^s * (f * shelfBox v m)).coeff i := by
  rw [coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · unfold shelfBox
    rw [Nat.add_comm l m,Nat.add_comm v m]
    exact stable_product m l v (i-s) f (by omega) (by omega)
  · rfl

theorem clipTail (f : ℤ[X]) (s m l v i : ℕ) (hl : i ≤ s+l) (hv : i ≤ s+v) :
    (X^s * (f * tail l m)).coeff i = (X^s * (f * tail v m)).coeff i := by
  cases m with
  | zero => rfl
  | succ m => exact clip f s m l v i hl hv

theorem rightSide (f : ℤ[X]) (w k L p r : ℕ) (hr : r < 2*w) :
    (f * (X^(2*w)*qbinom k 1 * shelfBox (w+L+1) p)).coeff (2*w+r) =
      (f * (X^(2*w)*qbinom k 1 * shelfBox w p)).coeff (2*w+r) +
      (f * (X^(3*w+1) * qbinom k 1 * qbinom (L+1) 1 * tail (w-1) p)).coeff (2*w+r) := by
  rw [Nat.add_assoc w L 1, spread, mul_add, mul_add, coeff_add, seg (L+1)]
  simp only [mul_sum, sum_mul, finsetSum_coeff]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  have h := clipTail (f*qbinom k 1) (3*w+1+d) p (w+d+1) (w-1) (2*w+r) (by omega) (by omega)
  rw [show 3*w+1+d=2*w+(w+d+1) by omega,pow_add] at h
  convert h using 2 <;> ring

theorem leftSide (A : ℤ[X]) (hA : ∀ i, 0 ≤ A.coeff i)
    (w k L p h r : ℕ) (hw : 2 ≤ w) (hr : r < 2*w) :
    (X^(2*w+(w+p+1)) * (A*qbinom k 1 * shelfBox (w+p+1) h * shelfBox (w+L+1) p)).coeff (2*w+r) ≤
    (A * shelfBox (w+p) (h+1) * (X^(2*w+2) * qbinom k 1 * shelfBox (w-2) p)).coeff (2*w+r) := by
  rw [clip _ _ _ _ (w-2) _ (by omega) (by omega), mul_right_comm (A*qbinom k 1) (shelfBox (w+p+1) h),
      clip _ _ _ _ (w+p-1) _ (by omega) (by omega)]
  have e := pos_add (increase (w+p-1) (w+p) (h+1) (by omega)) (one_more (w+p-1) h)
  simp only [sub_add_sub_cancel] at e
  have z := pos_mul (pos_mul hA (pos_mul (pos_mul (pos_x (2*w+2)) (pos_q k 1)) (pbox (w-2) p))) e (2*w+r)
  rw [mul_sub,coeff_sub,sub_nonneg] at z
  rw [show 2*w+(w+p+1)=2*w+2+(w+p-1) by omega, pow_add]
  unfold shelfBox at *
  simpa only [mul_assoc,mul_comm,mul_left_comm] using z

theorem packed (A : ℤ[X]) (hA : ∀ i, 0 ≤ A.coeff i)
    (w k L p h r : ℕ) (hw : 2 ≤ w) (hL : 3*k ≤ L) (hr : r < 2*w) :
    (X^(2*w) * (A * shelfBox (w+p+1) (h+1) * qbinom k 1 * shelfBox (w+L+1) p)).coeff (2*w+r) ≤
    (A * shelfBox (w+p) (h+1) * shelfBox (w+L) (p+2)).coeff (2*w+r) := by
  have z := pos_mul (pos_mul hA (pbox (w+p) (h+1))) (shelf w k L p hw hL) (2*w+r)
  rw [mul_sub, coeff_sub, sub_nonneg, mul_add, mul_add, coeff_add, coeff_add] at z
  refine le_trans ?_ z
  have y := add_le_add (le_of_eq (rightSide (A*shelfBox (w+p) (h+1)) w k L p r hr))
    (leftSide A hA w k L p h r hw hr)
  refine le_trans ?_ (le_trans y (le_of_eq (add_right_comm _ _ _)))
  rw [step, tail, ← coeff_add]
  apply le_of_eq
  congr 1
  ring

end Zudilin.Shelf

namespace Zudilin
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
  OMA.R_mo_85863_R1_H2_R1_H2_R1 _root_.Zudilin.Shelf

theorem overflow (n k a p i : ℕ) (hk : 0 < k)
    (hs : i < (2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k)+2*(n-2*a-2*p-2)) :
    ((X^((2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k *
      qbinom (n+k-(a+p+1)) (a+k) * qbinom k 1 * qbinom (n+3*k-1) p)).coeff i ≤
    ((X^(2*a*(a+2*k)+(p+2)*(p+2+2*(a+k))) * qbinom (a+k) k *
      qbinom (n+k-(a+(p+2))) (a+k) * qbinom (n+3*k) (p+2))).coeff i := by
  by_cases low : (2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k) ≤ i
  swap
  · rw [mul_assoc, mul_assoc, mul_assoc, coeff_X_pow_mul', if_neg low]
    exact pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)) (pos_q _ _) _
  let w := n-2*a-2*p-2
  let L := 2*a+p+3*k
  let r := i-((2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k))
  have hw : 0 < w := by unfold w; omega
  have ww : w+2*a+2*p+2 = n := by unfold w; omega
  have hr : r < 2*w := by unfold r w; omega
  have sw : (2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k) =
      (2*a*(a+2*k)+(p+2)*(p+2+2*(a+k)))+2*w := by nlinarith
  have rr : i-(2*a*(a+2*k)+(p+2)*(p+2+2*(a+k))) = 2*w+r := by unfold r; omega
  have hi : 2*a*(a+2*k)+(p+2)*(p+2+2*(a+k)) ≤ i := by omega
  rw [sw,pow_add]
  simp only [mul_assoc] at hi rr ⊢
  conv_lhs => rw [coeff_X_pow_mul', if_pos hi, rr]
  conv_rhs => rw [coeff_X_pow_mul', if_pos hi, rr]
  have e₁ : n+k-(a+p+1) = w+p+1+(a+k) := by omega
  have e₂ : n+k-(a+(p+2)) = w+p+(a+k) := by omega
  have e₃ : n+3*k-1 = w+L+1+p := by unfold L; omega
  have e₄ : n+3*k = w+L+(p+2) := by unfold L; omega
  rw [e₁,e₂,e₃]
  conv_rhs => rw [e₄]
  change (X^(2*w) * (qbinom (a+k) k * (shelfBox (w+p+1) (a+k) *
    (qbinom k 1 * shelfBox (w+L+1) p)))).coeff (2*w+r) ≤
    (qbinom (a+k) k * (shelfBox (w+p) (a+k) * shelfBox (w+L) (p+2))).coeff (2*w+r)
  by_cases big : 2 ≤ w
  · have z := packed _ (pos_q (a+k) k) w k L p (a+k-1) r big (by unfold L; omega) hr
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a+k)] at z
    simpa only [mul_assoc] using z
  have rs : r ≤ w := by omega
  have z := pos_mul (pos_mul (pos_q (a+k) k) (pbox (w+p) (a+k)))
    (insert_pair w k p (w+L) (by unfold L; omega)) (2*w+r)
  rw [mul_sub, coeff_sub, sub_nonneg] at z
  rw [coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left]
  rw [← mul_assoc (qbinom (a+k) k) (shelfBox (w+p) (a+k))]
  refine le_trans (le_of_eq ?_) z
  rw [show qbinom (a+k) k * shelfBox (w+p) (a+k) *
          (X^(2*w) * qbinom k 1 * qbinom (w+p) p) =
         X^(2*w) * (qbinom (a+k) k * (shelfBox (w+p) (a+k) * (qbinom k 1 * shelfBox w p))) by
        unfold shelfBox; ring,coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel_left]
  have eq (f : ℤ[X]) (m u v : ℕ) (hu : r ≤ u) (hv : r ≤ v) :
      (f * shelfBox u m).coeff r = (f * shelfBox v m).coeff r := by
    simpa using clip f 0 m u v r (by omega) (by omega)
  simp only [← mul_assoc]
  rw [eq _ p (w+L+1) w (by omega) rs, mul_right_comm _ (shelfBox (w+p+1) (a+k)),
      mul_right_comm _ (shelfBox (w+p) (a+k))]
  rw [mul_right_comm _ (shelfBox (w+p+1) (a+k)),mul_right_comm _ (shelfBox (w+p) (a+k))]
  exact eq _ _ _ _ (by omega) (by omega)

end Zudilin


namespace Zudilin
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1
namespace EdgeAudit

-- No carries occur when the sum of the nonnegative coefficients is below the base.
theorem digit (B : ℤ) (hB : 0 < B) (P : ℤ[X]) (i : ℕ)
    (hp : ∀ j, 0 ≤ P.coeff j) (hm : P.eval 1 < B) :
    (P.eval B / B^i) % B = P.coeff i := by
  induction i generalizing P
  all_goals
    have d : ∀ j, 0 ≤ (divX P).coeff j := fun j => by rw [coeff_divX]; exact hp _
    have n : 0 ≤ (divX P).eval 1 := by
      rw [eval_eq_sum_range]
      exact sum_nonneg (fun j _ => by simpa using d j)
    have e (z : ℤ) : P.eval z = P.coeff 0 + (divX P).eval z * z := by
      have t := congrArg (eval z) (divX_mul_X_add P)
      rw [eval_add,eval_mul,eval_X,eval_C,add_comm] at t
      exact t.symm
    have m := e 1
    rw [mul_one] at m
    have lo := hp 0
    have hi : P.coeff 0 < B := by omega
    first
    | rw [pow_zero,Int.ediv_one,e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt lo hi]
    | rename_i i ih
      have c : P.eval B / B = (divX P).eval B := by
        rw [e,Int.add_mul_ediv_right _ _ hB.ne', Int.ediv_eq_zero_of_lt lo hi, zero_add]
      rw [pow_succ',← Int.ediv_ediv_of_nonneg hB.le,c,ih _ d (by omega), coeff_divX]

def total (len : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun j u => u + f j) len

theorem total_eq (len : ℕ) (f : ℕ → ℕ) :
    (total len f : ℤ) = ∑ j ∈ range len, (f j : ℤ) := by
  induction len with
  | zero => simp [total]
  | succ len ih =>
    rw [sum_range_succ, ← ih, show total (len+1) f = total len f + f len by rfl]
    simp

def segment (x m : ℕ) : ℕ := if x=1 then m else (x^m-1)/(x-1)

lemma segment_eval (x m : ℕ) (hx : 0 < x) :
    (segment x m : ℤ) = ∑ j ∈ range m, (x:ℤ)^j := by
  by_cases b : x=1
  · simp [segment,b]
  have p : 0 < x-1 := by omega
  have r : x^m-1 = (∑ j ∈ range m, x^j)*(x-1) := by
    apply (Nat.cast_injective (R:=ℤ))
    have hp : 1 ≤ x^m := Nat.one_le_pow _ _ hx
    rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_sub hx]
    push_cast
    exact (geom_sum_mul (x:ℤ) m).symm
  rw [segment,if_neg b,r,Nat.mul_div_cancel _ p]
  push_cast
  rfl

lemma segment_pos (x m : ℕ) (hx : 0 < x) : 0 < segment x (m+1) := by
  have t : (0:ℤ) < (segment x (m+1) : ℤ) := by
    rw [segment_eval x _ hx, sum_range_succ']
    have h : (0:ℤ) ≤ ∑ i ∈ range m, (x:ℤ)^(i+1) :=
      sum_nonneg (fun _ _ => by positivity)
    simp only [pow_zero]
    omega
  exact_mod_cast t

def gaussian (x n : ℕ) : ℕ → ℕ
  | 0 => 1
  | m+1 => gaussian x n m * segment x (n-m) / segment x (m+1)

theorem gaussian_eq (x n m : ℕ) (hx : 0 < x) :
    (qbinom n m).eval (x:ℤ) = (gaussian x n m : ℤ) := by
  induction m with
  | zero => simp [qbinom,gaussian]
  | succ m ih =>
    have g := lower_ratio n m
    have v (b : ℕ) : 1-(X:ℤ[X])^b = (1-X)*(∑ i ∈ range b, X^i) := by
      linear_combination geom_sum_mul (X:ℤ[X]) b
    rw [v,v, mul_assoc,mul_assoc (1-X)] at g
    have u := mul_left_cancel₀ (show (1:ℤ[X])-X ≠ 0 by
      intro e
      have := congrArg (eval 0) e
      simp at this) g
    have e := congrArg (eval (x:ℤ)) u
    simp only [eval_mul, eval_finsetSum, eval_pow, eval_X,ih,← segment_eval _ _ hx] at e
    let a := segment x (m+1)
    let b := segment x (n-m)
    have pa : 0 < a := segment_pos x m hx
    have eq : (a:ℤ) * (qbinom n (m+1)).eval (x:ℤ) = (b:ℤ) * (gaussian x n m : ℤ) := e
    have nn : 0 ≤ (qbinom n (m+1)).eval (x:ℤ) := by
      rw [eval_eq_sum_range]
      exact sum_nonneg (fun j _ => mul_nonneg (pos_q _ _ _) (by positivity))
    let z := ((qbinom n (m+1)).eval (x:ℤ)).toNat
    have hz : (qbinom n (m+1)).eval (x:ℤ) = (z:ℤ) := (Int.toNat_of_nonneg nn).symm
    rw [hz] at eq ⊢
    have e' : a*z = b*gaussian x n m := by exact_mod_cast eq
    rw [gaussian,mul_comm (gaussian x n m)]
    change (z:ℤ) = ((b * gaussian x n m / a : ℕ) : ℤ)
    rw [← e', Nat.mul_div_cancel_left _ pa]

def mass (n k t x : ℕ) : ℕ :=
  total (n+1) fun a => total (n-a+1) fun p =>
    x^(2*a*(a+2*k)+p*(p+2*(a+k))+t*(2*n+4*k)) * gaussian x (a+k) k *
      gaussian x (n+k-(a+p+t)) (a+k) * gaussian x k t * gaussian x (n+3*k-t) p

noncomputable def pol (n k t : ℕ) : ℤ[X] :=
  ∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1),
    X^(2*a*(a+2*k)+p*(p+2*(a+k))+t*(2*n+4*k)) * qbinom (a+k) k *
      qbinom (n+k-(a+p+t)) (a+k) * qbinom k t * qbinom (n+3*k-t) p

theorem mass_eq (n k t x : ℕ) (hx : 0 < x) : (pol n k t).eval (x:ℤ) = (mass n k t x : ℤ) := by
  simp only [pol,mass,eval_finsetSum,eval_mul,eval_pow,eval_X,gaussian_eq _ _ _ hx,
    total_eq,Nat.cast_mul,Nat.cast_pow]

theorem pos (n k t : ℕ) : ∀ i, 0 ≤ (pol n k t).coeff i :=
  pos_sum _ _ (fun _ _ => pos_sum _ _ (fun _ _ =>
    pos_mul (pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)) (pos_q _ _)) (pos_q _ _)))

def base : ℕ := 1099511627776

def verify (n k : ℕ) : Bool :=
  decide (mass n k 0 1 < base) && decide (mass n k 1 1 < base) &&
  (List.range (4*n+8*k)).all (fun i =>
    decide (i+2 ≤ 3*n+4*k ∨ 4*n+8*k ≤ i+1 ∨
      (mass n k 1 base / base ^ i) % base ≤ (mass n k 0 base / base ^ i) % base))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ok3 : (List.range 27).all (fun k => verify 3 (k+1)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ok4 : (List.range 27).all (fun k => verify 4 (k+1)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ok5 : (List.range 27).all (fun k => verify 5 (k+1)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ok6 : (List.range 27).all (fun k => verify 6 (k+1)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem ok7 : (List.range 27).all (fun k => verify 7 (k+1)) = true := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem ok : verify 8 1 = true ∧ verify 8 2 = true ∧
    verify 9 1 = true ∧ verify 9 2 = true := by decide +kernel

theorem low (n k i : ℕ) (t : ℕ) (h : mass n k t 1 < base) :
    (pol n k t).coeff i = ((mass n k t base / base ^ i % base : ℕ) : ℤ) := by
  have m : (pol n k t).eval 1 < (base : ℤ) := by
    simpa using (show (pol n k t).eval ((1:ℕ):ℤ) < (base:ℤ) by
      rw [mass_eq _ _ _ _ (by decide)]
      exact_mod_cast h)
  rw [← digit (base : ℤ) (by decide) _ _ (pos _ _ _) m, mass_eq _ _ _ _ (by decide)]
  push_cast
  rfl

end EdgeAudit
open EdgeAudit

theorem bounded (n k i : ℕ) (_hn3 : 3 ≤ n) (hk : 0 < k) (_lo : n+5*k < i)
    (_hi : i+2*k < n*(n+4*k)) (_hi' : i+n < n*(n+4*k)) (hl : 3*n+4*k < i+2)
    (hu : i+1 < 4*n+8*k) (bound : (8 ≤ n ∧ n ≤ 9 ∧ k ≤ 2) ∨ (n ≤ 7 ∧ k ≤ 27)) :
    0 ≤ (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1), ((X^(2*a*(a+2*k)+(p)*((p)+2*(a+k))) * qbinom (a+k) k * qbinom (n+k-(a+(p))) (a+k) * qbinom (n+3*k) (p)) - (X^((2*a*(a+2*k)+(p)*((p)+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k * qbinom (n+k-(a+(p)+1)) (a+k) *
      qbinom k 1 * qbinom (n+3*k-1) (p)))).coeff i := by
  have h : verify n k = true := by
    rcases bound with h | h
    · rcases show n = 8 ∨ n = 9 by omega with rfl | rfl <;>
        rcases show k = 1 ∨ k = 2 by omega with rfl | rfl
      · exact ok.1
      · exact ok.2.1
      · exact ok.2.2.1
      · exact ok.2.2.2
    · have q : (List.range 27).all (fun j => verify n (j+1)) = true := by
        rcases show n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 by omega with rfl | rfl | rfl | rfl | rfl
        · exact ok3
        · exact ok4
        · exact ok5
        · exact ok6
        · exact ok7
      cases k with
      | zero => omega
      | succ k => exact List.all_eq_true.mp q k (List.mem_range.mpr (by omega))
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  have hi := (h.2 i (by omega)).resolve_left (by omega)
  have hj := hi.resolve_left (by omega)
  have pro : (pol n k 1).coeff i ≤ (pol n k 0).coeff i := by
    rw [low n k i 1 h.1.2, low n k i 0 h.1.1]
    exact_mod_cast hj
  simp only [sum_sub_distrib,coeff_sub,sub_nonneg]
  have z : qbinom k 0 = 1 := by simp [qbinom]
  simpa only [pol,one_mul,zero_mul,add_zero,z,mul_one,Nat.sub_zero] using pro

end Zudilin




namespace Zudilin
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
open OMA.R_mo_85863_R1_H2_R1_H2_R1

namespace Wire

noncomputable def rect (h w : ℕ) : ℤ[X] := qbinom (w+h) h
def Fits (f g : ℤ[X]) : Prop := ∀ i, 0 ≤ (g-f).coeff i

lemma Fits.trans {f g u : ℤ[X]} (h : Fits f g) (j : Fits g u) : Fits f u := by
  have v := pos_add j h
  rw [sub_add_sub_cancel] at v
  exact v

lemma Fits.mul {f g t : ℤ[X]} (h : Fits f g) (p : ∀ i, 0 ≤ t.coeff i) :
    Fits (t*f) (t*g) := by
  unfold Fits
  rw [← mul_sub]
  exact pos_mul p h

lemma Fits.add {f g u v : ℤ[X]} (h : Fits f g) (j : Fits u v) : Fits (f+u) (g+v) := by
  unfold Fits
  rw [show g+v-(f+u) = (g-f)+(v-u) by ring]
  exact pos_add h j

lemma Fits.atDeg {f g : ℤ[X]} (h : Fits f g) (i : ℕ) : f.coeff i ≤ g.coeff i := by
  simpa only [coeff_sub, sub_nonneg] using h i

lemma rect_pos (h w : ℕ) : ∀ i, 0 ≤ (rect h w).coeff i := pos_q _ _

lemma rect_w (h w : ℕ) :
    rect (h+1) (w+1) = rect (h+1) w + X^(w+1)*rect h (w+1) := grow w h

lemma rect_h (h w : ℕ) :
    rect (h+1) (w+1) = rect h (w+1) + X^(h+1)*rect (h+1) w := by
  unfold rect
  rw [show w+1+(h+1) = w+1+h+1 by omega, qbinom,show w+(h+1)=w+1+h by omega]

/-- Insert one specified entry in a weakly sorted list. -/
lemma put (h w s : ℕ) (le : s ≤ w) : Fits (X^s*rect h w) (rect (h+1) w) := by
  induction w, le using Nat.le_induction generalizing h with
  | base => exact one_more _ _
  | succ w _ ih =>
    induction h with
    | zero =>
      rw [rect_w]
      have h0 : rect 0 (w+1) = rect 0 w := by simp [rect,qbinom]
      rw [h0]
      unfold Fits
      rw [add_sub_right_comm]
      exact pos_add (ih 0) (pos_mul (pos_x _) (rect_pos _ _))
    | succ h step =>
      have m := (ih (h+1)).add (step.mul (pos_x (w+1)))
      rw [rect_w (h+1)]
      conv_lhs => rw [rect_w,mul_add,mul_left_comm (X^s)]
      exact m

lemma col (k u : ℕ) (le : k ≤ u+1) : Fits (qbinom k 1) (rect 1 u) := by
  cases k with
  | zero =>
    unfold Fits
    rw [qzero (by omega : 0 < 1),sub_zero]
    exact rect_pos _ _
  | succ k => exact increase k u 1 (by omega)

/-- The minimum of two new entries records how many maximal rows were
shortened. Their difference is the label in the one-row factor. -/
lemma two_slots (w h k : ℕ) (pw : 0 < w) :
    Fits (qbinom k 1 * rect h (w+1)) (rect h w * rect 2 (h+k)) := by
  induction h with
  | zero =>
    have z (u : ℕ) : rect 0 u = 1 := by simp [rect,qbinom]
    rw [z,z,mul_one,one_mul,zero_add]
    have b := put 1 k 0 (by omega)
    rw [pow_zero,one_mul] at b
    exact (col k k (by omega)).trans b
  | succ h ih =>
    have t := (put h w (w-1) (by omega)).mul (rect_pos 2 (h+k))
    have cap := ih.mul (pos_x (w+1))
    have cut := t.mul (pos_x 2)
    have z : X^(w+1) * (rect h w * rect 2 (h+k)) =
        (X:ℤ[X])^2 * (rect 2 (h+k) * (X^(w-1)*rect h w)) := by
      rw [show w+1=2+(w-1) by omega,pow_add]
      ring
    rw [z] at cap
    have joint := ((col k (h+k+1) (by omega)).mul (rect_pos (h+1) w)).add (cap.trans cut)
    rw [rect_w h w, mul_add,show h+1+k=h+k+1 by omega,rect_h 1 (h+k)]
    convert joint using 1 <;> ring

lemma rect_zero (u : ℕ) : rect 0 u = 1 := by simp [rect,qbinom]

lemma lift_two (W h k L : ℕ) (hlt : h+k+1 ≤ L) (hW : 0 < W) :
    Fits (X^2 * qbinom k 1 * rect h (W+1)) (rect 2 L * rect h W) := by
  have t := (two_slots W h k hW).mul (pos_x 2)
  have j : Fits (X^2 * rect 2 (h+k)) (rect 2 (h+k+1)) := by
    unfold Fits
    rw [rect_h 1 (h+k),add_sub_cancel_right]
    exact rect_pos _ _
  have u : Fits (rect 2 (h+k+1)) (rect 2 L) := increase _ _ _ hlt
  have m := (j.trans u).mul (rect_pos h W)
  rw [mul_left_comm _ (X^2)] at m
  rw [mul_assoc, mul_comm (rect 2 L)]
  exact t.trans m

lemma rect_expand (h w : ℕ) :
    rect (h+1) w = ∑ j ∈ range (w+1), X^j * rect h j := by
  induction w with
  | zero => simp [rect, OMA.R_mo_85863_R1.diag]
  | succ w ih => rw [sum_range_succ, ← ih, rect_w]

/-- Split at a common threshold. There are b entries at least T+1. -/
lemma threshold (r T L : ℕ) :
    rect r (T+1+L) = ∑ b ∈ range (r+1),
      X^((T+1)*b) * rect b L * rect (r-b) T := by
  induction r generalizing L with
  | zero => simp [rect_zero]
  | succ r ih =>
    rw [rect_expand, show T+1+L+1 = (T+1)+(L+1) by omega, sum_range_add,
      ← rect_expand, sum_range_succ' (n:=r+1)]
    simp only [mul_zero,pow_zero,one_mul,rect_zero, tsub_zero, Nat.succ_sub_succ_eq_sub]
    rw [add_comm]
    congr 1
    simp_rw [ih, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [rect_expand b L,mul_sum,sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.mul_succ,pow_add,pow_add]
    ring

lemma maximal (h w : ℕ) :
    rect h (w+1) = ∑ t ∈ range (h+1), X^((w+1)*t) * rect (h-t) w := by
  have z (t : ℕ) : rect t 0 = 1 := by simp [rect,OMA.R_mo_85863_R1.diag]
  simpa only [Nat.add_zero,z,mul_one] using threshold h w 0

lemma insert_many (h t w z : ℕ) (ht : t ≤ h) (hz : z ≤ w*t) :
    Fits (X^z * rect (h-t) w) (rect h w) := by
  induction t generalizing h z with
  | zero =>
    have : z = 0 := by omega
    simp only [this,pow_zero,one_mul,tsub_zero,Fits,sub_self,coeff_zero,le_refl,implies_true]
  | succ t ih =>
    rw [Nat.mul_succ] at hz
    let s := min z w
    have hs : s ≤ w := min_le_right _ _
    have r := ih (h-1) (z-s) (by omega) (by unfold s; omega)
    have u := (r.mul (pos_x s)).trans (put (h-1) w s hs)
    rw [← mul_assoc,← pow_add,show s+(z-s)=z by unfold s; omega,
      show h-1-t=h-(t+1) by omega, show h-1+1=h by omega] at u
    exact u

abbrev Triple := ℕ × ℕ × ℕ

def basket (L : ℕ) : Finset Triple :=
  ((range (L+1)) ×ˢ (range (L+1)) ×ˢ (range (L+1))).filter
    fun x => x.1 ≤ x.2.1 ∧ x.2.1 ≤ x.2.2

lemma in_basket (L x y z : ℕ) : (x,y,z) ∈ basket L ↔ x ≤ y ∧ y ≤ z ∧ z ≤ L := by
  simp [basket]; omega

def weight (z : Triple) : ℕ := z.1+z.2.1+z.2.2

lemma three (L : ℕ) :
    rect 3 L = ∑ z ∈ basket L, X^(weight z) := by
  let B := (range (L+1)).sigma fun z => (range (z+1)).sigma fun y => range (y+1)
  have eq : (∑ v ∈ basket L, (X:ℤ[X])^(weight v)) =
      ∑ v ∈ B, (X:ℤ[X])^(v.1+v.2.1+v.2.2) := by
    refine sum_bij' (fun v _ => ⟨v.2.2, v.2.1, v.1⟩) (fun v _ => (v.2.2,v.2.1,v.1)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x,y,z⟩ h
      rw [in_basket] at h
      simp [B]; omega
    · rintro ⟨x,y,z⟩ h
      simp [B] at h
      rw [in_basket]; dsimp; omega
    · intros; rfl
    · intros; rfl
    · rintro ⟨x,y,z⟩ _
      simp only [weight]
      congr 1
      omega
  rw [eq]
  unfold B
  rw [sum_sigma,rect_expand 2]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_sigma, rect_expand 1, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [rect_expand 0,mul_sum,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [rect_zero, mul_one, ← mul_assoc, ← pow_add, ← pow_add]

def staircase (x y z : ℕ) : Triple := (z,z+y,z+y+x)

lemma stairs_inj {x y z u v w : ℕ} (eq : staircase x y z = staircase u v w) :
    x=u ∧ y=v ∧ z=w := by
  simp only [staircase, Prod.mk.injEq] at eq
  omega

def inputCost (w : ℕ) (z : Triple) : ℕ := 2+(w+1)*z.1+z.2.1+z.2.2

def inputs (k h L w i : ℕ) : Finset Triple :=
  ((range (h+1)) ×ˢ range k ×ˢ range (L+2)).filter fun z => inputCost w z ≤ i

lemma in_inputs (k h L w i t j d : ℕ) :
    (t,j,d) ∈ inputs k h L w i ↔
    t ≤ h ∧ j < k ∧ d ≤ L+1 ∧ 2+(w+1)*t+j+d ≤ i := by
  rw [inputs,Finset.mem_filter,Finset.mem_product,Finset.mem_product]
  simp only [mem_range,inputCost]
  constructor
  · rintro ⟨⟨e,f,g⟩,v⟩
    exact ⟨by omega,f,by omega,v⟩
  · rintro ⟨e,f,g,v⟩
    exact ⟨⟨by omega,f,by omega⟩,v⟩

def normal (k : ℕ) (z : Triple) : Triple :=
  let (t,j,d) := z
  if k=1 then staircase (d%2) (d/2+1) t
  else staircase (2+j-2*(d%2)) (d/2) (2*t+d%2)

/-- Width four leaves five possible shifts for a single maximal row. -/
def edge : ℕ → ℕ → Triple
  | 0,d => staircase d 0 2
  | 1,0 => staircase 0 1 2
  | 1,1 => staircase 0 0 3
  | 1,2 => staircase 0 2 2
  | 1,_ => staircase 0 1 3
  | 2,0 => staircase 1 1 2
  | 2,1 => staircase 1 0 3
  | 2,_ => staircase 1 2 2
  | 3,0 => staircase 2 1 2
  | 3,_ => staircase 2 0 3
  | _,_ => staircase 3 1 2

lemma edge_ok (j d : ℕ) (h : j+d ≤ 4) :
    edge j d ∈ basket 6 ∧ 2 ≤ (edge j d).1 ∧
    3+j+d ≤ weight (edge j d) ∧ weight (edge j d) ≤ 7+j+d := by
  have f : ∀ x y : Fin 5, x.val+y.val ≤ 4 →
      edge x y ∈ basket 6 ∧ 2 ≤ (edge x y).1 ∧
      3+x.val+y.val ≤ weight (edge x y) ∧ weight (edge x y) ≤ 7+x.val+y.val := by
    decide +kernel
  exact f ⟨j,by omega⟩ ⟨d,by omega⟩ h

lemma edge_inj (j d j' d' : ℕ) (h : j+d ≤ 4) (h' : j'+d' ≤ 4)
    (eq : edge j d = edge j' d') : j=j' ∧ d=d' := by
  have f : ∀ x y u v : Fin 5, x.val+y.val ≤ 4 → u.val+v.val ≤ 4 →
      edge x y = edge u v → x.val=u.val ∧ y.val=v.val := by
    decide +kernel
  exact f ⟨j,by omega⟩ ⟨d,by omega⟩ ⟨j',by omega⟩ ⟨d',by omega⟩ h h' eq

def encode (k w : ℕ) (z : Triple) : Triple :=
  if k ≠ 1 ∧ w = 4 ∧ 0 < z.1 then edge z.2.1 z.2.2 else normal k z

lemma normal_inj (k t j d r u v : ℕ) (hj : j < k) (hu : u < k)
    (eq : normal k (t,j,d) = normal k (r,u,v)) : (t,j,d) = (r,u,v) := by
  simp only [normal] at eq
  by_cases b : k=1
  · rw [if_pos b, if_pos b] at eq
    have := stairs_inj eq
    simp only [Prod.mk.injEq]
    omega
  rw [if_neg b, if_neg b] at eq
  have := stairs_inj eq
  simp only [Prod.mk.injEq]
  omega

structure Room (k h L w i : ℕ) : Prop where
  pk : 0 < k
  width : 4 ≤ w
  size : 3*k+2 ≤ L
  extra : 2*h+3 ≤ L
  bound : i ≤ w+7+2*k
  last : w=4 → k≠1 → i ≤ 11

lemma narrow {k h L w i t j d : ℕ} (R : Room k h L w i)
    (z : (t,j,d) ∈ inputs k h L w i) (b : k≠1 ∧ w=4 ∧ 0<t) :
    t=1 ∧ j+d ≤ 4 := by
  have c := R.last b.2.1 b.1
  rw [in_inputs, b.2.1] at z
  omega

lemma encode_inj {k h L w i : ℕ} (R : Room k h L w i) :
    ∀ x ∈ inputs k h L w i, ∀ y ∈ inputs k h L w i,
      encode k w x = encode k w y → x=y := by
  rintro ⟨t,j,d⟩ x ⟨r,u,v⟩ y eq
  have p := (in_inputs ..).mp x
  have q := (in_inputs ..).mp y
  simp only [encode] at eq
  split at eq <;> rename_i bt <;> split at eq <;> rename_i br
  · obtain ⟨et,ht⟩ := narrow R x bt
    obtain ⟨er,hr⟩ := narrow R y br
    have := edge_inj _ _ _ _ ht hr eq
    simp only [Prod.mk.injEq]
    omega
  · have a := (edge_ok _ _ (narrow R x bt).2).2.1
    rw [eq] at a
    simp [normal,bt.1,staircase] at a
    omega
  · have a := (edge_ok _ _ (narrow R y br).2).2.1
    rw [← eq] at a
    simp [normal,br.1,staircase] at a
    omega
  · exact normal_inj _ _ _ _ _ _ _ p.2.1 q.2.1 eq

lemma encode_size {k h L w i : ℕ} (R : Room k h L w i)
    (z : Triple) (hz : z ∈ inputs k h L w i) :
    encode k w z ∈ basket L ∧ weight (encode k w z) ≤ inputCost w z ∧
      inputCost w z ≤ weight (encode k w z)+w*z.1 := by
  rcases z with ⟨t,j,d⟩
  have ⟨ht,hj,hd,hi⟩ := (in_inputs ..).mp hz
  have ⟨pk,pw,size,extra,bound,last⟩ := R
  simp only [encode,inputCost]
  split
  · rename_i b
    obtain ⟨et,H⟩ := narrow R hz b
    obtain ⟨mem,_,le,ge⟩ := edge_ok _ _ H
    have sub : basket 6 ⊆ basket L := by
      rintro ⟨x,y,z⟩ h
      rw [in_basket] at h ⊢
      omega
    rw [et, Nat.mul_one, Nat.mul_one]
    exact ⟨sub mem,by omega,by omega⟩
  rename_i b
  simp only [normal]
  have e : (w+1)*t=w*t+t := by ring
  by_cases small : k=1
  · have := Nat.mul_le_mul_right t pw
    rw [if_pos small]
    simp only [staircase,in_basket,weight]
    omega
  rw [if_neg small]
  simp only [staircase, in_basket, weight]
  by_cases zero : t=0
  · subst t; simp only [mul_zero]; omega
  have v : 5 ≤ w := by omega
  have : 5*t+w ≤ w*t+5 := by
    have pt : 1 ≤ t := by omega
    nlinarith
  omega

lemma line (k : ℕ) : qbinom k 1 = ∑ j ∈ range k, (X:ℤ[X])^j := by
  cases k with
  | zero => exact (sum_range_zero _).symm
  | succ k => simpa [rect,qbinom] using rect_expand 0 k

lemma supply (k h L w i : ℕ) :
    (X^2 * qbinom k 1 * rect 1 (L+1) * rect h (w+1)).coeff i =
    ∑ z ∈ inputs k h L w i,
      (X^(inputCost w z) * rect (h-z.1) w).coeff i := by
  have hr : rect 1 (L+1) = ∑ d ∈ range (L+2), (X:ℤ[X])^d := by
    simpa only [rect_zero,mul_one] using rect_expand 0 (L+1)
  rw [hr,line k,maximal h w, inputs]
  have f (z : Triple) : (if inputCost w z ≤ i then
      (X^(inputCost w z)*rect (h-z.1) w).coeff i else 0) =
      (X^(inputCost w z)*rect (h-z.1) w).coeff i := by
    split
    · rfl
    · rename_i hn
      rw [coeff_X_pow_mul', if_neg hn]
  rw [sum_filter]
  simp_rw [f]
  rw [mul_sum, finsetSum_coeff, sum_product]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum (range k) _ ((X:ℤ[X])^2), sum_mul, sum_mul, finsetSum_coeff, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum,sum_mul,finsetSum_coeff]
  refine sum_congr rfl fun d _ => ?_
  simp only [inputCost,pow_add]
  ring_nf

lemma one_high {k h L w i : ℕ} (R : Room k h L w i) :
    (X^2 * qbinom k 1 * rect 1 (L+1) * rect h (w+1)).coeff i ≤
      (rect 3 L * rect h w).coeff i := by
  rw [supply,three,sum_mul,finsetSum_coeff]
  let f := fun z : Triple => (X^(weight z) * rect h w).coeff i
  calc
    _ ≤ ∑ z ∈ inputs k h L w i, f (encode k w z) := by
      apply sum_le_sum
      intro z hz
      obtain ⟨_,le,cap⟩ := encode_size R z hz
      have ht : z.1 ≤ h := by
        have v := hz
        simp only [inputs,mem_filter,mem_product,mem_range] at v
        omega
      let c := weight (encode k w z)
      have t := (insert_many h z.1 w (inputCost w z-c) ht
        (by unfold c; omega)).mul (pos_x c)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le le] at t
      exact t.atDeg i
    _ ≤ ∑ z ∈ basket L, f z := by
      rw [← sum_image (show Set.InjOn (encode k w) ↑(inputs k h L w i) from encode_inj R)]
      exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr
        (fun z hz => (encode_size R z hz).1)) (fun z _ _ => pos_mul (pos_x _) (rect_pos _ _) _)

/-- Comparison of one threshold slice. Its common low part is restored
afterwards, by positivity of convolution. -/
lemma local_slice (a p k b W i : ℕ) (hk : 0 < k)
    (hn : 8 ≤ W+2*a+2*p+2) (large : 10 ≤ W+2*a+2*p+2 ∨ 3 ≤ k)
    (ha : a ≤ 1) (hp : p ≤ 3) (hb : b ≤ p) (hw : 2 ≤ W)
    (hd : 2*a*(a+2*k)+p*(p+2*(a+k)) ≤ 4*(a+p)+2+4*k)
    (hi : i+b*(W-1)+(2*a*(a+2*k)+p*(p+2*(a+k))) ≤ 2*W+4*(a+p)+4+4*k) :
    (X^2 * qbinom k 1 * rect b (3*k+2*a+p+1+1) * rect (a+k) (W+p+1)).coeff i ≤
      (rect (b+2) (3*k+2*a+p+1) * rect (a+k) (W+p)).coeff i := by
  by_cases z : b=0
  · subst b
    rw [rect_zero, mul_one]
    exact (lift_two (W+p) (a+k) k _ (by omega) (by omega)).atDeg _
  by_cases o : b=1
  · subst b
    apply one_high
    have e : a=0 ∨ a=1 := by omega
    have f : p=1 ∨ p=2 ∨ p=3 := by omega
    cases e <;> rename_i e <;> subst a <;> rcases f with rfl|rfl|rfl <;>
      norm_num at hd hi ⊢ <;> constructor <;> intros <;> omega
  exact High.pairs a p k b W i ha (by omega) hp hk (by omega)
    hb (by omega) hn hd hi

lemma mul_truncated {f g c : ℤ[X]} {i : ℕ}
    (h : ∀ j ≤ i, f.coeff j ≤ g.coeff j) (hc : ∀ j, 0 ≤ c.coeff j) :
    (f*c).coeff i ≤ (g*c).coeff i := by
  rw [coeff_mul,coeff_mul]
  refine sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (h _ ?_) (hc _)
  have : z.1+z.2=i := HasAntidiagonal.mem_antidiagonal.mp hz
  omega

lemma shifted_slice (a p k b W i : ℕ) (hk : 0 < k)
    (hn : 8 ≤ W+2*a+2*p+2) (large : 10 ≤ W+2*a+2*p+2 ∨ 3 ≤ k)
    (ha : a ≤ 1) (hp : p ≤ 3) (hb : b ≤ p) (hw : 2 ≤ W)
    (hd : 2*a*(a+2*k)+p*(p+2*(a+k)) ≤ 4*(a+p)+2+4*k)
    (hi : i+(2*a*(a+2*k)+p*(p+2*(a+k))) ≤ 4*W+4*(a+p)+2+4*k) :
    let L := 3*k+2*a+p+1
    let T := W-2
    ((X^(2*W) * qbinom k 1 * rect (a+k) (W+p+1)) *
      (X^((T+1)*b) * rect b (L+1) * rect (p-b) T)).coeff i ≤
    (rect (a+k) (W+p) * (X^((T+1)*(b+2)) * rect (b+2) L *
      rect (p+2-(b+2)) T)).coeff i := by
  intro L T
  let s := (T+1)*(b+2)
  have xs : (X:ℤ[X])^(2*W) * X^((T+1)*b) = X^s * X^2 := by
    rw [← pow_add,← pow_add]
    congr 1
    dsimp [s,T]
    rw [Nat.mul_add]
    omega
  have x :
      (X^(2*W) * qbinom k 1 * rect (a+k) (W+p+1)) *
        (X^((T+1)*b) * rect b (L+1) * rect (p-b) T) =
      X^s * ((X^2 * qbinom k 1 * rect b (L+1) * rect (a+k) (W+p+1)) * rect (p-b) T) := by
    linear_combination
      (qbinom k 1*rect (a+k) (W+p+1)*rect b (L+1)*rect (p-b) T)*xs
  have y :
      rect (a+k) (W+p) * (X^((T+1)*(b+2)) * rect (b+2) L * rect (p+2-(b+2)) T) =
      X^s * ((rect (b+2) L * rect (a+k) (W+p)) * rect (p-b) T) := by
    rw [Nat.add_sub_add_right]
    unfold s
    ring
  rw [x,y,coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · rename_i hs
    refine mul_truncated (fun j hj => local_slice a p k b W j hk hn large ha hp hb hw hd ?_)
      (rect_pos _ _)
    have hs' : s = b*(W-1) + 2*(W-1) := by
      unfold s
      rw [show T+1=W-1 by unfold T; omega]
      ring
    omega
  · exact le_rfl

lemma full_slice (a p k W i : ℕ) (hk : 0 < k)
    (hn : 8 ≤ W+2*a+2*p+2) (large : 10 ≤ W+2*a+2*p+2 ∨ 3 ≤ k)
    (ha : a ≤ 1) (hp : p ≤ 3) (hw : 2 ≤ W)
    (hd : 2*a*(a+2*k)+p*(p+2*(a+k)) ≤ 4*(a+p)+2+4*k)
    (hi : i+(2*a*(a+2*k)+p*(p+2*(a+k))) ≤ 4*W+4*(a+p)+2+4*k) :
    let L := 3*k+2*a+p+1
    let T := W-2
    ((X^(2*W) * qbinom k 1 * rect (a+k) (W+p+1)) * rect p (T+1+(L+1))).coeff i ≤
      (rect (a+k) (W+p) * rect (p+2) (T+1+L)).coeff i := by
  intro L T
  rw [threshold p T (L+1),threshold (p+2) T L,mul_sum,mul_sum,finsetSum_coeff,finsetSum_coeff]
  let f := fun b : ℕ =>
    (rect (a+k) (W+p) * (X^((T+1)*b) * rect b L * rect (p+2-b) T)).coeff i
  have pf (b : ℕ) : 0 ≤ f b :=
    pos_mul (rect_pos _ _) (pos_mul (pos_mul (pos_x _) (rect_pos _ _)) (rect_pos _ _)) _
  refine le_trans (b:=∑ b ∈ range (p+1), f (b+2))
    (sum_le_sum (fun b hb => shifted_slice a p k b W i hk hn large ha hp
      (Nat.le_of_lt_succ (mem_range.mp hb)) hw hd hi)) ?_
  change _ ≤ ∑ b ∈ range (p+2+1), f b
  rw [← sum_image (f:=f) (g:=fun b : ℕ => b+2) (by
    intro b _ c _ eq
    exact Nat.add_right_cancel eq)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun b _ _ => pf b)
  intro b hb
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
  simp only [mem_range] at hc ⊢
  omega

lemma ranges (a p k : ℕ) (hk : 0 < k)
    (hd : 2*a*(a+2*k)+p*(p+2*(a+k)) ≤ 4*(a+p)+2+4*k) :
    a ≤ 1 ∧ p ≤ 3 ∧ (a+p ≤ 3) ∧ (3 ≤ k → a+p ≤ 2) := by
  have oa : a ≤ 1 := by
    by_contra! h
    have h' : 4*p ≤ p*(p+2*(a+k)) := by
      nlinarith [Nat.mul_le_mul_left p (show 4 ≤ p+2*(a+k) by omega)]
    nlinarith [Nat.mul_le_mul_right k (show 2 ≤ a by omega)]
  have op : p ≤ 3 := by
    by_contra! h
    nlinarith [Nat.mul_le_mul_right k (show 4 ≤ p by omega),
      Nat.mul_le_mul_left p (show 4 ≤ p by omega), Nat.mul_le_mul_left a hk]
  refine ⟨oa,op,?_⟩
  have e : a=0 ∨ a=1 := by omega
  have f : p=0 ∨ p=1 ∨ p=2 ∨ p=3 := by omega
  rcases e with rfl|rfl <;> rcases f with rfl|rfl|rfl|rfl <;> norm_num at hd ⊢ <;> omega

noncomputable def plus (n k a p : ℕ) : ℤ[X] :=
  X^(2*a*(a+2*k)+p*(p+2*(a+k))) * qbinom (a+k) k *
    qbinom (n+k-(a+p)) (a+k) * qbinom (n+3*k) p

noncomputable def minus (n k a p : ℕ) : ℤ[X] :=
  X^((2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k *
    qbinom (n+k-(a+p+1)) (a+k) * qbinom k 1 * qbinom (n+3*k-1) p

lemma pairwise (n k a p i : ℕ) (hk : 0 < k)
    (hn : 8 ≤ n) (large : 10 ≤ n ∨ 3 ≤ k) (hi : i+1 < 4*n+8*k) :
    (minus n k a p).coeff i ≤ (plus n k a (p+2)).coeff i := by
  let W := n-2*a-2*p-2
  let E := 2*a*(a+2*k)+p*(p+2*(a+k))
  let Y := 2*a*(a+2*k)+(p+2)*(p+2+2*(a+k))
  by_cases low : i < E+(2*n+4*k)+2*W
  · exact overflow n k a p i hk low
  have cap : E ≤ 4*(a+p)+2+4*k := by unfold W at low; omega
  obtain ⟨ha,hp,v,u⟩ := ranges a p k hk cap
  have hw : 2 ≤ W := by unfold W; omega
  have eq : W+2*a+2*p+2=n := by unfold W; omega
  have sh : E+(2*n+4*k)=Y+2*W := by unfold Y E; nlinarith
  have yi : Y ≤ i := by omega
  let T := W-2
  let L := 3*k+2*a+p+1
  have left :
      minus n k a p =
      X^Y * (((X^(2*W) * qbinom k 1 * rect (a+k) (W+p+1)) *
        rect p (T+1+(L+1))) * qbinom (a+k) k) := by
    unfold minus rect
    change X^(E+(2*n+4*k)) * _ * _ * _ * _ = _
    rw [sh,pow_add,show n+k-(a+p+1)=W+p+1+(a+k) by omega,
      show n+3*k-1=T+1+(L+1)+p by unfold T L; omega]
    ring
  have right :
      plus n k a (p+2) =
      X^Y * ((rect (a+k) (W+p) * rect (p+2) (T+1+L)) * qbinom (a+k) k) := by
    unfold plus rect
    unfold Y
    rw [show n+k-(a+(p+2))=W+p+(a+k) by omega,
      show n+3*k=T+1+L+(p+2) by unfold T L; omega]
    ring
  rw [left,right,coeff_X_pow_mul',if_pos yi,coeff_X_pow_mul', if_pos yi]
  refine mul_truncated ?_ (pos_q _ _)
  intro j hj
  exact full_slice a p k W j hk (by omega) (by omega) ha hp hw cap
    (show j+E ≤ 4*W+4*(a+p)+2+4*k by omega)

theorem large_band (n k i : ℕ) (hk : 0 < k)
    (hn : 8 ≤ n) (large : 10 ≤ n ∨ 3 ≤ k) (hi : i+1 < 4*n+8*k) :
    0 ≤ (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1),
      (plus n k a p - minus n k a p)).coeff i := by
  rw [finsetSum_coeff]
  refine sum_nonneg fun a _ => ?_
  simp only [finsetSum_coeff,coeff_sub,sum_sub_distrib,sub_nonneg]
  apply le_trans (sum_le_sum (fun p _ => pairwise n k a p i hk hn large hi))
  apply forward (n-a+1) (fun p => (plus n k a p).coeff i)
  · intro p
    exact pos_mul (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)) (pos_q _ _) _
  · intro p hp
    unfold plus
    simp [qzero (show n+k-(a+p)<a+k by omega)]

end Wire
end Zudilin


namespace Zudilin
namespace SmallCert
open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1 OMA.R_mo_85863_R1_H2_R1
open OMA.R_mo_85863_R1_H2_R1_H2_R1

/- For rows 3 through 7, put Y = X^k and multiply by (X;X)_n.
The cleared polynomial is a finite tensor of integer coefficients indexed by
the exponents of Y and X. Only its first nine Y slices affect this band.
We divide each slice by (X;X)_n independently using causal sequences. -/
abbrev Seq := ℕ → ℤ

def delay (d : ℕ) (f : Seq) : Seq := fun i => if d ≤ i then f (i-d) else 0

def dif (d : ℕ) (f : Seq) : Seq := f - delay d f

theorem dl_add (d : ℕ) (f g : Seq) : delay d (f+g) = delay d f + delay d g := by
  funext i; simp only [delay,Pi.add_apply]; split <;> simp

theorem dl_sub (d : ℕ) (f g : Seq) : delay d (f-g) = delay d f - delay d g := by
  funext i; simp only [delay,Pi.sub_apply]; split <;> simp

theorem dl_mul (a b : ℕ) (f : Seq) : delay a (delay b f) = delay (a+b) f := by
  funext i; simp only [delay,Nat.sub_sub]; split_ifs <;> first | rfl | omega

theorem dl_comm (a b : ℕ) (f : Seq) : delay a (dif b f) = dif b (delay a f) := by
  rw [dif,dl_sub,dl_mul,dif,dl_mul,add_comm a b]

theorem df_comm (a b : ℕ) (f : Seq) : dif a (dif b f) = dif b (dif a f) := by
  simp only [dif,dl_sub,dl_mul,add_comm a b]
  abel

theorem df_add (d : ℕ) (f g : Seq) : dif d (f+g) = dif d f + dif d g := by
  rw [dif,dl_add,dif,dif]; abel

def front : ℕ → Seq → Seq
  | 0, f => f
  | n+1, f => dif (n+1) (front n f)

theorem front_delay (n d : ℕ) (f : Seq) : front n (delay d f) = delay d (front n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [front,ih,←dl_comm,front]

theorem front_add (n : ℕ) (f g : Seq) : front n (f+g) = front n f + front n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [front,ih,df_add,front,front]

theorem df_inj (d : ℕ) (h : 0<d) : Function.Injective (dif d) := by
  intro f g e
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hi := congrFun e i
    simp only [dif, Pi.sub_apply, delay] at hi
    split at hi
    · rw [ih (i-d) (by omega)] at hi
      omega
    · omega

theorem front_inj (n : ℕ) : Function.Injective (front n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact fun _ _ h => ih (df_inj (n+1) (by omega) h)

theorem front_coeff (n : ℕ) (P : ℤ[X]) :
    front n P.coeff = (P * qPoch n).coeff := by
  induction n with
  | zero => simp [qPoch,front]
  | succ n ih =>
    rw [front,ih,poch_end,←mul_assoc,mul_sub,mul_one,mul_comm _ (X^(n+1))]
    funext i
    simp only [dif, delay, Pi.sub_apply,coeff_sub, coeff_X_pow_mul']

def rise (d : ℕ) (f : Seq) (i : ℕ) : ℤ :=
  if _h : 0 < d ∧ d ≤ i then f i + rise d f (i-d) else f i
termination_by i
decreasing_by omega

def solve : ℕ → Seq → Seq
  | 0, f => f
  | n+1, f => solve n (rise (n+1) f)

theorem front_solve (n : ℕ) (f : Seq) : front n (solve n f) = f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [solve,front,ih]
    funext i; simp only [dif,Pi.sub_apply,delay]
    rw [rise]; split_ifs <;> omega

def cut (b : ℕ) (f : Seq) := ∀ i, b ≤ i → f i = 0

theorem cut_dif (b d : ℕ) (f : Seq) (h : cut b f) : cut (b+d) (dif d f) := by
  intro i hi; simp only [dif,Pi.sub_apply,delay,if_pos (show d ≤ i by omega)]
  rw [h i (by omega),h _ (by omega),sub_zero]

theorem cut_dif_mul (b d m : ℕ) (f : Seq) (h : cut (b+d) (dif d f)) :
    cut (b+d*m) (dif (d*m) f) := by
  induction m with
  | zero =>
    intro i hi
    simp [dif,delay]
  | succ m ih =>
    rw [Nat.mul_succ]
    intro i hi
    have e := ih (i-d) (by omega)
    have l := h i (by omega)
    simp only [dif,delay,Pi.sub_apply,if_pos (show d ≤ i by omega),
      if_pos (show d*m ≤ i-d by omega),if_pos (show d*m+d ≤ i by omega)] at e l ⊢
    rw [Nat.sub_sub,add_comm d (d*m)] at e
    omega

/- Use backward differences with unequal steps. For a list of length n
the leading step is a multiple of n. Each step removes one denominator
and changes the cutoff by the difference between the two step sizes. -/
def mix : List ℕ → Seq → Seq
  | [],f => f
  | d::l,f => mix l (dif d f)

def admiss : List ℕ → Prop
  | [] => True
  | d::l => 0<d ∧ (l.length+1) ∣ d ∧ admiss l

theorem cut_mix (l : List ℕ) (b : ℕ) (f : Seq)
    (h : cut (b + ∑ i ∈ range l.length, (i+1)) (front l.length f))
    (hm : admiss l) : cut (b+l.sum) (mix l f) := by
  induction l generalizing f b with
  | nil => simpa [front,mix] using h
  | cons d l ih =>
    rw [List.length_cons,sum_range_succ,←add_assoc,front] at h
    rw [admiss] at hm
    obtain ⟨j,hj⟩ := hm.2.1
    have u := cut_dif_mul _ _ j _ h
    rw [←hj] at u
    have eq (n : ℕ) : front n (dif d f) = dif d (front n f) := by
      induction n with
      | zero => rfl
      | succ n ir => rw [front,ir,df_comm,front]
    rw [add_right_comm b,←eq] at u
    rw [List.sum_cons,←add_assoc,mix]
    exact ih (b+d) (dif d f) u hm.2.2

theorem mix_sub (l : List ℕ) (f g : Seq) :
    mix l (f-g) = mix l f - mix l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons d l ih =>
    have e : dif d (f-g) = dif d f - dif d g := by rw [dif,dl_sub,dif,dif]; abel
    rw [mix,e,ih,mix,mix]

theorem mix_add (l : List ℕ) (f g : Seq) :
    mix l (f+g) = mix l f + mix l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons d l ih => rw [mix,df_add,ih,mix,mix]

theorem mix_mul (l : List ℕ) (s : ℤ) (f : Seq) :
    mix l (fun i => s*f i) = fun i => s*mix l f i := by
  induction l generalizing f with
  | nil => rfl
  | cons d l ih =>
    have e : dif d (fun i => s*f i) = fun i => s*dif d f i := by
      funext i; simp only [dif,delay,Pi.sub_apply]
      split <;> ring
    rw [mix,e,ih,mix]

theorem mix_delay (l : List ℕ) (d : ℕ) (f : Seq) :
    mix l (delay d f) = delay d (mix l f) := by
  induction l generalizing f with
  | nil => rfl
  | cons m l ih => rw [mix,←dl_comm,ih,mix]

theorem cut_zero (l : List ℕ) (b : ℕ) (f : Seq) (h : cut b f) :
    cut (b+l.sum) (mix l f) := by
  induction l generalizing b f with
  | nil => simpa [mix] using h
  | cons d l ih => rw [List.sum_cons,←add_assoc,mix];exact ih _ _ (cut_dif _ _ _ h)

/- All mixtures of n differences annihilate a polynomial of degree
less than n once the arguments have entered its domain. -/
def regular (b n : ℕ) (f : Seq) :=
  ∀ l : List ℕ, l.length=n → cut (b+l.sum) (mix l f)

theorem times_index (n b : ℕ) (f : Seq) (h : regular b n f) :
    regular b (n+1) (fun i => i*f i) := by
  induction n generalizing b f with
  | zero =>
    intro l _
    apply cut_zero
    intro i hi
    have u := h [] rfl i (by simpa using hi)
    rw [mix] at u
    change (i:ℤ)*f i=0
    rw [u,mul_zero]
  | succ n ih =>
    intro l hl
    cases l with
    | nil => simp at hl
    | cons d l =>
      have ht : regular (b+d) n (dif d f) := by
        intro w hw
        rw [add_assoc,←List.sum_cons,←mix]
        exact h _ (by simp [hw])
      have len : l.length = n+1 := by simpa using hl
      have ev : dif d (fun i => i*f i) =
          (fun i => i*dif d f i) + (fun i => (d:ℤ) * delay d f i) := by
        funext i
        simp only [dif,Pi.add_apply,Pi.sub_apply,delay]
        split
        · rename_i hp;rw [Int.natCast_sub hp];ring
        · ring
      intro i hi
      rw [List.sum_cons] at hi
      rw [mix,ev,mix_add,Pi.add_apply,ih _ _ ht l len i (by omega),mix_mul]
      simp only [mix_delay,delay,if_pos (show d ≤ i by omega),h l len (i-d) (by omega),mul_zero,zero_add]

def hor : List ℤ → Seq
  | [], _ => 0
  | x::l, i => x + i*hor l i

theorem hor_cut (p : List ℤ) (n : ℕ) (h : p.length ≤ n) :
    regular 0 n (hor p) := by
  induction n generalizing p with
  | zero =>
    have : p=[] := by simpa using h
    subst p
    intro l _
    exact cut_zero _ _ _ (fun _ _ => rfl)
  | succ n ih =>
    cases p with
    | nil => intro l _;exact cut_zero _ _ _ (fun _ _ => rfl)
    | cons x p =>
      intro l hl i hi
      have hc : mix l (fun _ => x) i = 0 := by
        cases l with
        | nil => simp at hl
        | cons d l =>
          rw [List.sum_cons,zero_add] at hi
          rw [mix]
          apply cut_zero l d _ _ i hi
          intro j hj; simp [dif,delay,hj]
      rw [show hor (x::p) = (fun _ => x) + fun j => j*hor p j by rfl,
        mix_add,Pi.add_apply,hc, times_index n 0 _ (ih p (by simpa using h)) l hl i hi,add_zero]


/- The finite vectors are written from lowest degree to highest.
Checks of an initial segment use uniqueness of causal division. -/
abbrev Vec := List ℤ
abbrev Grid := List Vec

def rd : Vec → Seq
  | [], _ => 0
  | x::_, 0 => x
  | _::v, i+1 => rd v i

def addV : Vec → Vec → Vec
  | [],v => v
  | u,[] => u
  | x::u,y::v => (x+y)::addV u v

def subV (u v : Vec) := addV u (v.map fun x => -x)

def pushV (d : ℕ) (u : Vec) := List.replicate d (0:ℤ) ++ u

theorem rd_add (u v : Vec) : rd (addV u v) = rd u + rd v := by
  funext i
  induction u generalizing v i with
  | nil => simp [addV,rd]
  | cons x u ih =>
    cases v with
    | nil => simp [addV,rd]
    | cons y v => cases i <;> simp [addV,rd,ih]

theorem rd_sub (u v : Vec) : rd (subV u v) = rd u - rd v := by
  rw [subV,rd_add]
  funext i
  simp only [Pi.add_apply,Pi.sub_apply,sub_eq_add_neg]
  congr 1
  induction v generalizing i with
  | nil => simp [rd]
  | cons x v ih => cases i <;> simp [rd,ih]

theorem rd_push (d : ℕ) (v : Vec) : rd (pushV d v) = delay d (rd v) := by
  funext i
  induction d generalizing i with
  | zero => simp [pushV,delay]
  | succ d ih =>
    rw [show pushV (d+1) v = 0::pushV d v by simp [pushV,List.replicate_succ]]
    cases i with
    | zero => simp [rd,delay]
    | succ i => simpa only [rd,delay,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub] using ih i

theorem rd_cut (v : Vec) : cut v.length (rd v) := by
  intro i hi
  induction v generalizing i with
  | nil => rfl
  | cons x v ih => cases i with
    | zero => simp at hi
    | succ i => exact ih i (by simpa using hi)

def lowerV (m : ℕ) (v : Vec) : Vec := subV v (pushV m v)
def frontV : ℕ → Vec → Vec
  | 0,v => v
  | n+1,v => lowerV (n+1) (frontV n v)

theorem rd_lower (d : ℕ) (v : Vec) : rd (lowerV d v) = dif d (rd v) := by
  rw [lowerV,rd_sub,rd_push,dif]

theorem rd_front (n : ℕ) (v : Vec) : rd (frontV n v) = front n (rd v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [frontV,rd_lower,ih,front]

def early (b : ℕ) (f g : Seq) := ∀ i, i < b → f i = g i

theorem early_front (n b : ℕ) (f g : Seq) (e : early b (front n f) (front n g)) :
    early b f g := by
  induction n with
  | zero => exact e
  | succ n ih =>
    apply ih
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i rec =>
      have v := e i hi
      simp only [front,dif,Pi.sub_apply,delay] at v
      split at v
      · rw [rec (i-(n+1)) (by omega) (by omega)] at v
        omega
      · omega

def emptyV : ℕ → Vec → Bool
  | _, [] => true
  | 0,_ => true
  | n+1, x::u => x == 0 && emptyV n u

theorem emptyV_ok (n : ℕ) (u : Vec) (e : emptyV n u = true) :
    ∀ i, i < n → rd u i = 0 := by
  intro i hi
  induction n generalizing u i with
  | zero => omega
  | succ n ih =>
    cases u with
    | nil => rfl
    | cons x u =>
      simp [emptyV] at e
      cases i with
      | zero => exact e.1
      | succ i => exact ih _ e.2 _ (by omega)

def valid (n b : ℕ) (v c : Vec) := emptyV b (subV (frontV n c) v)
theorem valid_ok (n b : ℕ) (v c : Vec) (h : valid n b v c = true) :
    early b (solve n (rd v)) (rd c) := by
  apply early_front n
  rw [front_solve]
  intro i hi
  have g := emptyV_ok _ _ h i hi
  rw [rd_sub,rd_front,Pi.sub_apply] at g
  omega

def horVec (l : Vec) (i : ℕ) : ℤ := l.foldr (fun x y => x + (i:ℤ)*y) 0

theorem horVec_eq (l : Vec) (i : ℕ) : horVec l i = hor l i := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold horVec at *; rw [List.foldr_cons,ih,hor]

def residual (L : ℤ) (p : Vec) : ℕ → Vec → Vec
  | _, [] => []
  | j, x::v => (L*x-horVec p j)::residual L p (j+1) v

theorem res_ok (L : ℤ) (p v : Vec) (j i : ℕ) (hi : i<v.length) :
    rd (residual L p j v) i = L * rd v i - hor p (j+i) := by
  induction v generalizing j i with
  | nil => simp at hi
  | cons x v ih =>
    cases i with
    | zero => simp [residual,rd,horVec_eq]
    | succ i =>
      rw [residual,rd,rd,ih (j+1) i (by simpa using hi),Nat.add_right_comm]
      rfl

def countV : ℕ → Vec → Bool
  | _,[] => true
  | 0,_ => true
  | n+1,x::v => decide (0 ≤ x) && countV n v

theorem countV_ok (n : ℕ) (v : Vec) (e : countV n v = true) :
    ∀ i, i<n → 0 ≤ rd v i := by
  induction n generalizing v with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases v with
    | nil => exact le_refl _
    | cons x v =>
      simp [countV] at e
      cases i with
      | zero => exact e.1
      | succ i => exact ih _ e.2 _ (by omega)

theorem drop_rd (d i : ℕ) (v : Vec) : rd (v.drop d) i = rd v (i+d) := by
  induction d generalizing v with
  | zero => simp
  | succ d ih =>
    cases v with
    | nil => simp [rd]
    | cons x v => simpa [rd] using ih v

/- Check the first m values, then take forward differences of step m
and continue. The last difference vanishes by the denominator identity. -/
def checkDiff : List ℕ → Vec → Bool
  | [],_ => true
  | m::l,v => countV m v && checkDiff l (subV (v.drop m) v)

theorem checkDiff_ok (l : List ℕ) (v : Vec) (e : checkDiff l v = true)
    (b : ℕ) (f : Seq) (eq : ∀ i, i < l.sum → rd v i = f (i+b))
    (good : admiss l) (c : cut (b+l.sum) (mix l f)) :
    ∀ i, b ≤ i → 0 ≤ f i := by
  induction l generalizing v b f with
  | nil =>
    intro i hi
    rw [mix,List.sum_nil,add_zero] at c
    rw [c i hi]
  | cons m l ih =>
    simp only [checkDiff,Bool.and_eq_true] at e
    rw [admiss] at good
    rw [List.sum_cons,mix,←add_assoc] at c
    rw [List.sum_cons] at eq
    have step : ∀ i, i<l.sum → rd (subV (v.drop m) v) i = dif m f (i+(b+m)) := by
      intro j hj
      rw [rd_sub,Pi.sub_apply,drop_rd,eq _ (by omega),eq _ (by omega)]
      simp only [dif,Pi.sub_apply,delay,if_pos (show m ≤ j+(b+m) by omega)]
      rw [show j+m+b = j+(b+m) by omega,show j+(b+m)-m = j+b by omega]
    have hd := ih _ e.2 (b+m) _ step good.2.2 c
    intro i hi
    induction i using Nat.strong_induction_on with
    | h i rec =>
      by_cases l : i < b+m
      · have y := countV_ok _ _ e.1 (i-b) (by omega)
        rw [eq _ (by omega),Nat.sub_add_cancel (by omega)] at y
        exact y
      have a := hd i (by omega)
      have z := rec (i-m) (by omega) (by omega)
      simp only [dif,Pi.sub_apply,delay,if_pos (show m ≤ i by omega)] at a
      omega

/- Each p is a signed polynomial lower bound after scaling by L.
The proposed initial values c must first pass the denominator check. -/
def checkLower (l : List ℕ) (b : ℕ) (L : ℤ) (v p c : Vec) : Bool :=
  let h := b + l.sum
  let u := residual L p 0 c
  decide (p.length ≤ l.length) && decide (v.length ≤ b + ∑ i ∈ range l.length, (i+1)) &&
    decide (h ≤ c.length) && valid l.length h v c && countV b u && checkDiff l (u.drop b)

theorem checkLower_ok (l : List ℕ) (b : ℕ) (L : ℤ) (v p c : Vec)
    (good : admiss l) (h : checkLower l b L v p c = true) (i : ℕ) :
    hor p i ≤ L * solve l.length (rd v) i := by
  simp only [checkLower,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl,hv⟩,hc⟩,he⟩,h0⟩,hd⟩ := h
  let f : Seq := fun j => L * solve l.length (rd v) j - hor p j
  have e (j : ℕ) (hj : j < b+l.sum) : rd (residual L p 0 c) j = f j := by
    rw [res_ok _ _ _ _ _ (by omega), Nat.zero_add,←valid_ok _ _ _ _ he j hj]
  suffices 0 ≤ f i from sub_nonneg.mp this
  by_cases hi : i < b
  · rw [←e _ (by omega)]; exact countV_ok _ _ h0 i hi
  apply checkDiff_ok l _ hd b f _ good _ i (by omega)
  · intro j hj; rw [drop_rd,e _ (by omega)]
  · have z := cut_mix l b (solve l.length (rd v)) (by
      rw [front_solve]; exact fun j hj => rd_cut v j (by omega)) good
    intro j hj
    change mix l ((fun j => L * solve l.length (rd v) j) - hor p) j = 0
    rw [mix_sub,Pi.sub_apply,mix_mul]
    dsimp only
    rw [z _ hj,hor_cut p l.length hl l rfl _ (by omega)]
    simp

noncomputable def interp : Vec → ℤ[X]
  | [] => 0
  | x::v => C x + X * interp v

theorem interp_coeff (v : Vec) : (interp v).coeff = rd v := by
  funext i
  induction v generalizing i with
  | nil => simp [interp,rd]
  | cons x v ih =>
    cases i <;> simp only [interp,rd,coeff_add,coeff_C,coeff_X_mul,ih] <;> simp

theorem interp_add (v w : Vec) : interp (addV v w) = interp v + interp w := by
  ext i; rw [coeff_add,interp_coeff,rd_add,Pi.add_apply,interp_coeff,interp_coeff]

theorem interp_sub (v w : Vec) : interp (subV v w) = interp v - interp w := by
  ext i; rw [coeff_sub,interp_coeff,rd_sub,Pi.sub_apply,interp_coeff,interp_coeff]

theorem interp_push (i : ℕ) (v : Vec) : interp (pushV i v) = X^i * interp v := by
  ext j; rw [coeff_X_pow_mul',interp_coeff,rd_push,interp_coeff]; rfl

noncomputable def realize (k : ℕ) : Grid → ℤ[X]
  | [] => 0
  | v::g => interp v + X^k * realize k g

def addG : Grid → Grid → Grid
  | [], v => v
  | u, [] => u
  | x::u, y::v => addV x y :: addG u v

def subG (g h : Grid) := addG g (h.map (fun v => subV [] v))
def shift (s d : ℕ) (g : Grid) := List.replicate s ([]:Vec) ++ g.map (pushV d)
def oneG : Grid := [[1]]
def atom (s d : ℕ) (g : Grid) : Grid := subG g (shift s d g)

theorem eval_add (k : ℕ) (g h : Grid) :
    realize k (addG g h) = realize k g + realize k h := by
  induction g generalizing h with
  | nil => simp [addG,realize]
  | cons x g ih =>
    cases h with
    | nil => simp [addG,realize]
    | cons y h => rw [addG,realize,interp_add,ih,realize,realize];ring

theorem eval_sub (k : ℕ) (g h : Grid) :
    realize k (subG g h) = realize k g - realize k h := by
  rw [subG,eval_add,sub_eq_add_neg]
  congr 1
  induction h with
  | nil => simp [realize]
  | cons v h ih => rw [List.map_cons,realize,interp_sub,interp,ih,realize];ring

theorem eval_shift (k s d : ℕ) (g : Grid) :
    realize k (shift s d g) = X^(d+s*k) * realize k g := by
  unfold shift
  induction s with
  | zero =>
    simp only [Nat.zero_mul,add_zero,List.replicate_zero,List.nil_append]
    induction g with
    | nil => simp [realize]
    | cons v g ih => rw [List.map_cons,realize,interp_push,ih,realize];ring
  | succ s ih =>
    rw [List.replicate_succ,List.cons_append,realize,interp,ih,Nat.succ_mul,
       ←Nat.add_assoc,pow_add];ring

theorem eval_atom (k s d : ℕ) (g : Grid) :
    realize k (atom s d g) = (1-X^(d+s*k)) * realize k g := by
  rw [atom,eval_sub,eval_shift,sub_mul,one_mul]

def gauss (g : Grid) : ℕ → ℕ → Grid
  | _,0 => g
  | 0,_+1 => []
  | n+1,m+1 => addG (gauss g n m) (shift 0 (m+1) (gauss g n (m+1)))

theorem eval_gauss (k : ℕ) (g : Grid) (n m : ℕ) :
    realize k (gauss g n m) = qbinom n m * realize k g := by
  induction n generalizing m with
  | zero => cases m <;> simp [gauss,realize,qbinom]
  | succ n ih =>
    cases m with
    | zero => simp [gauss,qbinom]
    | succ m => rw [gauss,eval_add,eval_shift,ih,ih,qbinom];simp only [Nat.zero_mul,add_zero];ring

def atoms (s d : ℕ) (g : Grid) : ℕ → Grid
  | 0 => g
  | l+1 => atom s (d-l) (atoms s d g l)

theorem eval_atoms (k s d : ℕ) (g : Grid) (l : ℕ) (hl : l ≤ d) :
    realize k (atoms s d g l) =
      (qbinom (d+s*k) l * qPoch l) * realize k g := by
  rw [q_cancel]
  induction l with
  | zero => simp [atoms]
  | succ l ih =>
    rw [atoms,eval_atom,ih (by omega),prod_range_succ,show d+s*k-l=d-l+s*k by omega];ring

def sumG (f : ℕ → Grid) : ℕ → Grid
  | 0 => []
  | n+1 => addG (sumG f n) (f n)

theorem eval_sum (k : ℕ) (f : ℕ → Grid) (n : ℕ) :
    realize k (sumG f n) = ∑ i ∈ range n, realize k (f i) := by
  induction n with
  | zero => simp [sumG,realize]
  | succ n ih => rw [sumG,eval_add,ih,sum_range_succ]

/- Clear a single summand, where z = 0 or 1 is the number of
forbidden labels. The index u gives the width left after their removal. -/
def block (n a p z : ℕ) : Grid :=
  if 2*a+p+z ≤ n then
    let u := n-(2*a+p+z)
    let e := 2*a*a+p*(p+2*a)+2*n*z
    let b := 4*a+2*p+4*z
    let g := gauss (gauss (gauss oneG n p) (n-p) u) (n-p-u) a
    let g := if z = 1 then atom 1 0 g else g
    let g := atoms 0 (a+z) g a
    let g := atoms 1 (a+u) g (a+u)
    shift b e (atoms 3 (n-z) g p)
  else []

def tensor (n : ℕ) : Grid :=
  sumG (fun a => sumG (fun p => subG (block n a p 0) (block n a p 1)) (n-a+1)) (n+1)

theorem collapse (n a p z u k : ℕ) (sz : n = 2*a+p+z+u)
    (hz : z ≤ 1) (hk : 0 < k) :
    (qbinom (n-z+3*k) p * qPoch p) *
      ((qbinom (a+u+1*k) (a+u) * qPoch (a+u)) *
        ((qbinom (a+z+0*k) a * qPoch a) *
          ((qbinom k z * qPoch z) *
            (qbinom (n-p-u) a * (qbinom (n-p) u * (qbinom n p * 1)))))) =
    qbinom (a+k) k * qbinom (n+k-(a+p+z)) (a+k) *
      qbinom k z * qbinom (n+3*k-z) p * qPoch n := by
  rw [Nat.one_mul,Nat.zero_mul,add_zero,show n-z+3*k=n+3*k-z by omega]
  have f : qbinom (a+u+k) (a+u) * qPoch (a+u) =
      qbinom (a+k) k * qbinom (n+k-(a+p+z)) (a+k) * (qPoch a * qPoch u) := by
    apply mul_right_cancel₀ (poch_ne k)
    have A := qFactor (show a+u ≤ a+u+k by omega)
    have B := qFactor (show k ≤ a+k by omega)
    have C := qFactor (show a+k ≤ n+k-(a+p+z) by omega)
    rw [show a+u+k-(a+u)=k by omega] at A
    rw [show a+k-k=a by omega] at B
    rw [show n+k-(a+p+z)-(a+k)=u by omega, show n+k-(a+p+z)=a+u+k by omega] at C
    rw [mul_assoc,A,←C]
    rw [show n+k-(a+p+z)=a+u+k by omega]
    linear_combination -(qbinom (a+u+k) (a+k) * qPoch u) * B
  have eq : qbinom n p * (qbinom (n-p) u * (qbinom (n-p-u) a *
      (qbinom (a+z) a * (qPoch a * (qPoch a * (qPoch z * (qPoch u * qPoch p))))))) =
      qPoch n := by
    have A := qFactor (show a ≤ a+z by omega)
    have B := qFactor (show a ≤ n-p-u by omega)
    have C := qFactor (show u ≤ n-p by omega)
    have D := qFactor (show p ≤ n by omega)
    rw [Nat.add_sub_cancel_left] at A
    rw [show n-p-u-a=a+z by omega] at B
    calc
      _ = qbinom n p * (qPoch p * (qbinom (n-p) u * (qPoch u *
          (qbinom (n-p-u) a * (qPoch a * (qbinom (a+z) a * (qPoch a * qPoch z))))))) := by ring
      _ = _ := by rw [A,B,C,D]
  rw [f]
  linear_combination (qbinom (a+k) k * qbinom (n+k-(a+p+z)) (a+k) * qbinom k z *
    qbinom (n+3*k-z) p) * eq


theorem eval_block (n a p z k : ℕ) (hz : z ≤ 1) (hk : 0 < k) (hp : a+p ≤ n) :
    realize k (block n a p z) =
      X^(2*a*(a+2*k)+p*(p+2*(a+k)) + (2*n+4*k)*z) *
      qbinom (a+k) k * qbinom (n+k-(a+p+z)) (a+k) *
      qbinom k z * qbinom (n+3*k-z) p * qPoch n := by
  by_cases h : 2*a+p+z ≤ n
  · let u := n-(2*a+p+z)
    have g (v : Grid) : realize k (if z=1 then atom 1 0 v else v) =
        (qbinom k z * qPoch z) * realize k v := by
      rw [q_cancel]
      interval_cases z
      · simp
      · simp [eval_atom]
    have one : realize k oneG = 1 := by simp [realize,oneG,interp]
    unfold block
    rw [if_pos h]
    dsimp only
    rw [eval_shift, eval_atoms _ _ _ _ _ (by omega),eval_atoms _ _ _ _ _ (by omega),
        eval_atoms _ _ _ _ _ (by omega),g,eval_gauss,eval_gauss,eval_gauss,one]
    rw [collapse n a p z u k (by dsimp [u];omega) hz hk]
    rw [show 2*a*a+p*(p+2*a)+2*n*z+(4*a+2*p+4*z)*k =
       2*a*(a+2*k)+p*(p+2*(a+k)) + (2*n+4*k)*z by ring]
    ring
  · simp [block,h,realize,qzero (show n+k-(a+p+z) < a+k by omega)]

theorem eval_tensor (n k : ℕ) (hk : 0<k) :
    realize k (tensor n) =
    (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1),
    ((X^(2*a*(a+2*k)+p*(p+2*(a+k))) * qbinom (a+k) k *
      qbinom (n+k-(a+p)) (a+k) * qbinom (n+3*k) p) -
     (X^((2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k *
      qbinom (n+k-(a+p+1)) (a+k) * qbinom k 1 * qbinom (n+3*k-1) p))) * qPoch n := by
  rw [tensor,eval_sum,sum_mul]
  apply sum_congr rfl
  intro a ha
  have := mem_range.mp ha
  rw [eval_sum,sum_mul]
  apply sum_congr rfl
  intro p hp
  have := mem_range.mp hp
  rw [eval_sub,eval_block _ _ _ _ _ (by omega) hk (by omega),
      eval_block _ _ _ _ _ (by omega) hk (by omega),sub_mul]
  simp [qbinom]

def combine (n k : ℕ) : Grid → Seq
  | [] => 0
  | v::g => solve n (rd v) + delay k (combine n k g)

theorem combine_ok (n k : ℕ) (g : Grid) :
    front n (combine n k g) = (realize k g).coeff := by
  induction g with
  | nil =>
    have hz (n : ℕ) : front n 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => rw [front,ih]; funext i; simp [dif,delay]
    rw [combine,hz,realize]; funext; simp
  | cons v g ih =>
    rw [combine,front_add,front_solve,front_delay,ih,realize]
    funext i
    rw [coeff_add,interp_coeff,coeff_X_pow_mul']
    rfl


/- On i = j*k + x with k = x+y and 0 ≤ x < k, the argument
of the s-th slice is (j+1-s)*x + (j-s)*y. Substitute these affine
forms in the lower bounds and certify that all bivariate coefficients
are nonnegative after translations by (11,0) and (0,11). -/
def score (x y : ℕ) : Grid → ℤ
  | [] => 0
  | v::g => hor v y + x * score x y g

theorem hor_add (u v : Vec) (y : ℕ) :
    hor (addV u v) y = hor u y + hor v y := by
  induction u generalizing v with
  | nil => simp [addV,hor]
  | cons a u ih =>
    cases v with
    | nil => simp [addV,hor]
    | cons b v => rw [addV,hor,hor,hor,ih];ring

theorem score_add (x y : ℕ) (g h : Grid) :
    score x y (addG g h) = score x y g + score x y h := by
  induction g generalizing h with
  | nil => simp [addG,score]
  | cons a g ih =>
    cases h with
    | nil => simp [addG,score]
    | cons b h => rw [addG,score,score,score,hor_add,ih];ring

def checkGrid (g : Grid) : Bool :=
  g.all (fun v => v.all (fun z => decide (0 ≤ z)))

theorem score_nonneg (x y : ℕ) (g : Grid) (h : checkGrid g = true) :
    0 ≤ score x y g := by
  induction g with
  | nil => exact le_refl _
  | cons v g ih =>
    rw [checkGrid,List.all_cons,Bool.and_eq_true] at h
    rw [score]
    apply add_nonneg _ (mul_nonneg (by positivity) (ih h.2))
    have e := h.1
    clear h
    induction v with
    | nil => exact le_refl _
    | cons z v iv =>
      simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at e
      rw [hor];exact add_nonneg e.1 (mul_nonneg (by positivity) (iv e.2))

def scaleG (a : ℕ) (g : Grid) := g.map (fun v => v.map (fun z => (a:ℤ)*z))
theorem score_scale (x y a : ℕ) (g : Grid) :
    score x y (scaleG a g) = (a:ℤ)*score x y g := by
  have line (v : Vec) : hor (v.map (fun z => (a:ℤ)*z)) y = a * hor v y := by
    induction v with
    | nil => simp [hor]
    | cons z v ih => rw [List.map_cons,hor,ih,hor];ring
  unfold scaleG
  induction g with
  | nil => simp [score]
  | cons v g ih => rw [List.map_cons,score,score,line,ih];ring

def move (j u v : ℕ) (g : Grid) : Grid :=
  addG (scaleG ((j+1)*u+j*v) g)
    (addG ([]::scaleG (j+1) g) (scaleG j (g.map fun a => 0::a)))

theorem score_move (x y j u v : ℕ) (g : Grid) :
    score x y (move j u v g) = (((j+1)*(x+u)+j*(y+v) : ℕ) : ℤ) * score x y g := by
  have e : score x y (g.map fun a => 0::a) = y * score x y g := by
    induction g with
    | nil => simp [score]
    | cons a g ih => rw [List.map_cons,score,score,hor,ih];ring
  rw [move,score_add,score_add,score_scale,score,hor,score_scale,score_scale,e]
  push_cast;ring

def substGrid (j u v : ℕ) : Vec → Grid
  | [] => []
  | a::p => addG [[a]] (move j u v (substGrid j u v p))

theorem score_subst (x y j u v : ℕ) (p : Vec) :
    score x y (substGrid j u v p) = hor p ((j+1)*(x+u)+j*(y+v)) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [substGrid,score_add,score_move,ih,hor]
    simp [score,hor]

def cone : ℕ → ℕ → ℕ → Grid → Grid
  | _,_,_,[] => []
  | 0,u,v,p::_ => substGrid 0 u v p
  | j+1,u,v,p::ps => addG (substGrid (j+1) u v p) (cone j u v ps)

def envelope (n : ℕ) (L : ℤ) : Grid → Grid → Prop
  | _,[] => True
  | [],_::_ => False
  | g::gs,p::ps => (∀ i, hor p i ≤ L * solve n (rd g) i) ∧ envelope n L gs ps

theorem score_le (n j u v x y k : ℕ) (L : ℤ) (g p : Grid)
    (h : envelope n L g p) (hl : j < p.length)
    (hk : k = x+u+(y+v)) (hx : x+u < k) :
    score x y (cone j u v p) ≤ L * combine n k g (j*k+(x+u)) := by
  induction j generalizing p g with
  | zero =>
    cases p with
    | nil => simp at hl
    | cons a p =>
      cases g with
      | nil => simp [envelope] at h
      | cons z g =>
        rw [envelope] at h
        rw [cone,score_subst,combine,Pi.add_apply]
        simp only [delay,zero_mul,zero_add,one_mul,add_zero, if_neg (not_le.mpr hx)]
        exact h.1 _
  | succ j ih =>
    cases p with
    | nil => simp at hl
    | cons a p =>
      cases g with
      | nil => simp [envelope] at h
      | cons z g =>
        rw [envelope] at h
        rw [cone,score_add,score_subst,combine,Pi.add_apply,mul_add L]
        have t := ih g p h.2 (by simpa using hl)
        rw [show (j+1+1)*(x+u)+(j+1)*(y+v) = (j+1)*k+(x+u) by rw [hk];ring]
        apply add_le_add (h.1 _)
        rw [Nat.succ_mul]
        simp only [delay,if_pos (show k≤j*k+k+(x+u) by omega),show j*k+k+(x+u)-k=j*k+(x+u) by omega]
        exact t

theorem from_cone (n j k i : ℕ) (L : ℤ) (g p : Grid)
    (h : envelope n L g p) (hl : j < p.length) (hL : 0<L)
    (hk : 21 ≤ k) (hi : j*k ≤ i) (ht : i < (j+1)*k)
    (h1 : checkGrid (cone j 11 0 p) = true)
    (h2 : checkGrid (cone j 0 11 p) = true) :
    0 ≤ combine n k g i := by
  rw [Nat.succ_mul] at ht
  have main (x y u v : ℕ) (hx : x+u=i-j*k) (hy : y+v=k-(i-j*k))
      (hz : checkGrid (cone j u v p) = true) : 0 ≤ combine n k g i := by
    have H := score_le n j u v x y k L g p h hl (by omega) (by omega)
    rw [show j*k+(x+u)=i by omega] at H
    exact nonneg_of_mul_nonneg_right ((score_nonneg x y _ hz).trans H) hL
  by_cases b : 11 ≤ i-j*k
  · exact main (i-j*k-11) (k-(i-j*k)) 11 0 (by omega) (by omega) h1
  · exact main (i-j*k) (k-(i-j*k)-11) 0 11 (by omega) (by omega) h2


def validGrid (g h : Grid) : Bool :=
  (subG g h).all (fun v => v.all (fun z => z == 0))

theorem validGrid_ok (k : ℕ) (g h : Grid) (ok : validGrid g h = true) :
    realize k g = realize k h := by
  have e (l : Grid) (hl : l.all (fun v => v.all (fun z => z == 0)) = true) :
      realize k l = 0 := by
    induction l with
    | nil => rfl
    | cons v g ih =>
      rw [List.all_cons,Bool.and_eq_true] at hl
      rw [realize,ih hl.2,mul_zero,add_zero]
      have h0 := hl.1
      clear hl
      induction v with
      | nil => rfl
      | cons x v iv =>
        simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h0
        rw [interp,h0.1,iv h0.2];simp
  have z := e _ ok
  rw [eval_sub] at z
  exact sub_eq_zero.mp z

def verifyBoxes (p : Grid) (j : ℕ) :=
  checkGrid (cone j 11 0 p) && checkGrid (cone j 0 11 p)

def verifyEnvelope (l : List ℕ) (b : ℕ) (L : ℤ) :
    Grid → Grid → Grid → Bool
  | _,[],_ => true
  | g::gs,p::ps,c::cs => checkLower l b L g p c && verifyEnvelope l b L gs ps cs
  | _,_,_ => false

theorem verifyEnvelope_ok (l : List ℕ) (b : ℕ) (L : ℤ) (g p c : Grid)
    (good : admiss l)
    (h : verifyEnvelope l b L g p c = true) : envelope l.length L g p := by
  induction p generalizing g c with
  | nil => cases g <;> simp [envelope]
  | cons v p ih =>
    cases g with
    | nil => cases c <;> simp [verifyEnvelope] at h
    | cons w g =>
      cases c with
      | nil => simp [verifyEnvelope] at h
      | cons d c =>
        rw [verifyEnvelope, Bool.and_eq_true] at h
        exact ⟨checkLower_ok _ _ _ _ _ _ good h.1, ih _ _ h.2⟩

theorem large (n k i : ℕ) (hk : 27 ≤ k) (lo : 4*k ≤ i) (hi : i < 9*k)
    (g p : Grid) (L : ℤ) (hL : 0<L) (h : envelope n L g p)
    (pl : 9 ≤ p.length)
    (v : (List.range 5).all (fun w => verifyBoxes p (w+4)) = true) :
    0 ≤ combine n k g i := by
  let j := i/k
  have hp : 0<k := by omega
  have hj : 4 ≤ j := (Nat.le_div_iff_mul_le hp).mpr lo
  have h9 : j < 9 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have low : j*k ≤ i := Nat.div_mul_le_self _ _
  have high : i < (j+1)*k := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (i/k))
  rw [List.all_eq_true] at v
  have t := v (j-4) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hj,verifyBoxes,Bool.and_eq_true] at t
  exact from_cone n j k i L g p h (by omega) hL (by omega) low high t.1 t.2

def grade (n : ℕ) : Prop := ∀ k i : ℕ, 28 ≤ k → 4*k ≤ i → i+1 < 4*n+8*k →
    0 ≤ combine n k (tensor n) i

theorem grade_ok (n : ℕ) (l : List ℕ) (b : ℕ) (L : ℤ) (g p c : Grid)
    (hn : n≤7) (len : l.length=n) (good : admiss l) (hL : 0<L)
    (h : validGrid (tensor n) g = true)
    (pl : 9 ≤ p.length)
    (v : verifyEnvelope l b L g p c = true)
    (w : (List.range 5).all (fun r => verifyBoxes p (r+4)) = true) : grade n := by
  intro k i hk lo hi
  have e : combine n k (tensor n) = combine n k g := by
    apply front_inj
    rw [combine_ok,combine_ok,validGrid_ok _ _ _ h]
  rw [e]
  have env := verifyEnvelope_ok l b L g p c good v
  rw [len] at env
  exact large n k i (by omega) lo (by omega) g p L hL env pl w

set_option maxHeartbeats 3000000 in
def g3 : Grid := [[1],[0,-1,-1,-1],[0,1,1,2,1,1],[0,0,-1,-2,-2,-1,-1],[0,0,1,1,2,1,0,-1,-1],[0,0,0,-1,-3,-3,0,3,4,2,1],[0,0,0,0,0,3,4,0,-5,-6,-3,-1],[0,0,0,0,0,0,-2,-3,0,4,5,2],[0,0,0,0,0,0,0,1,0,-1,-2,-1],[0,0,0,0,0,0,0,0,0,2,3,2,0,-1],[0,0,0,0,0,0,0,0,0,0,-2,-3,-3,-1],[0,0,0,0,0,0,0,0,0,0,0,2,3,3,1],[0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1],[],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,1,1]]
set_option maxHeartbeats 3000000 in
def p3 : Grid := [[30,36,6],[-18,-36,-18],[0,0,36],[-72,72,-42],[-234,72,18],[0,-504,18],[-2976,864,-48],[0,-684,36],[-1080,288,-18]]
set_option maxHeartbeats 3000000 in
def c3 : Grid := [[1,1,2,3,4,5,7,8,10,12,14,16,19,21,24,27,30,33,37,40,44,48,52,56,61],[0,-1,-2,-4,-6,-9,-12,-16,-20,-25,-30,-36,-42,-49,-56,-64,-72,-81,-90,-100,-110,-121,-132,-144,-156],[0,1,2,5,8,13,18,25,32,41,50,61,72,85,98,113,128,145,162,181,200,221,242,265,288],[0,0,-1,-3,-6,-10,-16,-22,-30,-39,-49,-60,-73,-86,-101,-117,-134,-152,-172,-192,-214,-237,-261,-286,-313],[0,0,1,2,5,8,12,16,21,26,32,38,45,52,60,68,77,86,96,106,117,128,140,152,165],[0,0,0,-1,-4,-8,-12,-16,-19,-22,-24,-26,-27,-28,-28,-28,-27,-26,-24,-22,-19,-16,-12,-8,-3],[0,0,0,0,0,3,7,10,12,13,12,10,7,2,-4,-11,-20,-30,-41,-54,-68,-83,-100,-118,-137],[0,0,0,0,0,0,-2,-5,-7,-8,-8,-7,-5,-2,2,7,13,20,28,37,47,58,70,83,97],[0,0,0,0,0,0,0,1,1,1,0,-1,-3,-5,-8,-11,-15,-19,-24,-29,-35,-41,-48,-55,-63]]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem grid3 : validGrid (tensor 3) g3 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem tails3 : verifyEnvelope [6, 2, 1] 16 72 g3 p3 c3 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cones3 : (List.range 5).all (fun r => verifyBoxes p3 (r+4)) = true := by decide +kernel
theorem grade3 : grade 3 := by
  exact grade_ok 3 [6, 2, 1] 16 72 g3 p3 c3 (by decide) rfl
    (by simp [admiss]) (by decide) grid3 (by decide) tails3 cones3
set_option maxHeartbeats 3000000 in
def g4 : Grid := [[1],[0,-1,-1,-1,-1],[0,1,1,2,2,2,1,1],[0,0,-1,-2,-3,-3,-3,-2,-1,-1],[0,0,1,1,3,3,4,3,1,0,0,-1],[0,0,0,-1,-2,-5,-5,-5,-2,2,3,5,3,2,1],[0,0,0,0,0,2,5,8,7,3,-4,-9,-10,-8,-5,-2,-1],[0,0,0,0,0,0,-1,-4,-8,-8,-5,4,11,13,12,6,3,1],[0,0,0,0,0,0,0,0,3,5,6,3,-4,-9,-12,-9,-4,-2],[0,0,0,0,0,0,0,0,0,-2,-3,-3,2,8,11,10,4,0,-2,-1],[0,0,0,0,0,0,0,0,0,0,1,4,2,-3,-12,-15,-12,-5,2,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,-2,-2,2,9,15,15,10,3,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-2,-5,-10,-11,-9,-5,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,6,6,4,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-3,-6,-6,-5,-1,1,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,3,5,5,3,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-3,-4,-4,-4,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,2,1],[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1]]
set_option maxHeartbeats 3000000 in
def p4 : Grid := [[510,756,180,12],[-580,-748,-360,-48],[-780,432,360,120],[-2,-617,144,-192],[-2,-1400,36,180],[-44372,21700,-2952,-48],[-8,-88610,8280,-168],[-335402,114871,-11808,288],[-2,-142016,10404,-276]]
set_option maxHeartbeats 3000000 in
def c4 : Grid := [[1,1,2,3,5,6,9,11,15,18,23,27,34,39,47,54,64,72,84,94,108,120,136,150,169,185,206,225,249,270,297,321,351,378,411,441,478],[0,-1,-2,-4,-7,-11,-16,-23,-31,-41,-53,-67,-83,-102,-123,-147,-174,-204,-237,-274,-314,-358,-406,-458,-514,-575,-640,-710,-785,-865,-950,-1041,-1137,-1239,-1347,-1461,-1581],[0,1,2,5,9,16,24,37,51,71,93,122,153,193,235,287,342,408,477,559,644,743,846,964,1086,1225,1368,1529,1695,1880,2070,2281,2497,2735,2979,3246,3519],[0,0,-1,-3,-7,-13,-23,-36,-54,-77,-106,-141,-184,-234,-293,-361,-439,-527,-627,-738,-862,-999,-1150,-1315,-1496,-1692,-1905,-2135,-2383,-2649,-2935,-3240,-3566,-3913,-4282,-4673,-5088],[0,0,1,2,6,11,21,33,51,72,102,134,177,224,283,346,424,506,605,709,831,959,1108,1262,1439,1623,1831,2046,2288,2537,2815,3101,3417,3742,4100,4466,4867],[0,0,0,-1,-3,-9,-17,-31,-48,-71,-98,-131,-168,-212,-260,-315,-375,-442,-514,-594,-679,-772,-871,-978,-1091,-1213,-1341,-1478,-1622,-1775,-1935,-2105,-2282,-2469,-2664,-2869,-3082],[0,0,0,0,0,2,7,17,31,51,74,102,132,166,200,238,274,313,349,387,420,455,483,512,533,554,565,576,575,573,558,541,509,475,424,370,298],[0,0,0,0,0,0,-1,-5,-14,-27,-46,-67,-92,-118,-145,-171,-197,-219,-239,-254,-264,-267,-264,-251,-230,-198,-155,-99,-31,53,151,266,398,549,718,909,1120],[0,0,0,0,0,0,0,0,3,8,17,28,41,54,67,78,88,93,95,91,82,64,40,5,-38,-94,-160,-241,-333,-443,-566,-708,-865,-1044,-1239,-1458,-1695]]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem grid4 : validGrid (tensor 4) g4 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem tails4 : verifyEnvelope [12, 6, 2, 1] 16 1728 g4 p4 c4 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cones4 : (List.range 5).all (fun r => verifyBoxes p4 (r+4)) = true := by decide +kernel
theorem grade4 : grade 4 := by
  exact grade_ok 4 [12, 6, 2, 1] 16 1728 g4 p4 c4 (by decide) rfl
    (by simp [admiss]) (by decide) grid4 (by decide) tails4 cones4
set_option maxHeartbeats 3000000 in
def g5 : Grid := [[1],[0,-1,-1,-1,-1,-1],[0,1,1,2,2,3,2,2,1,1],[0,0,-1,-2,-3,-4,-5,-4,-4,-3,-2,-1,-1],[0,0,1,1,3,4,6,6,7,5,4,2,1],[0,0,0,-1,-2,-4,-7,-9,-9,-9,-6,-2,1,3,5,3,3,2,1],[0,0,0,0,0,2,4,9,12,15,13,9,1,-6,-12,-14,-13,-11,-7,-4,-2,-1],[0,0,0,0,0,0,-1,-3,-8,-13,-18,-19,-14,-4,8,19,25,25,21,15,9,5,2,1],[0,0,0,0,0,0,0,0,2,5,11,16,20,16,6,-7,-21,-30,-31,-26,-20,-11,-6,-3,-1],[0,0,0,0,0,0,0,0,0,-1,-3,-8,-13,-16,-13,-2,12,26,34,33,25,15,6,1,0,-1],[0,0,0,0,0,0,0,0,0,0,0,2,5,12,15,12,-1,-19,-37,-46,-41,-28,-11,1,7,6,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-7,-13,-14,-4,14,38,55,56,43,23,3,-8,-8,-5,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,7,10,7,-5,-24,-45,-55,-52,-37,-18,-3,4,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-4,-3,4,16,30,40,42,34,22,10,2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,-7,-17,-27,-34,-33,-25,-13,-3,3,4,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,15,25,33,33,26,13,1,-7,-8,-6,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-10,-19,-28,-33,-30,-21,-10,0,5,5,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,12,18,22,22,18,12,6,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-5,-8,-11,-12,-12,-9,-6,-3,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,7,10,11,9,5,1,-2,-3,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-5,-6,-8,-8,-5,-2,-1,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,4,5,5,5,5,3,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-3,-3,-3,-2,-1],[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1]]
set_option maxHeartbeats 3000000 in
def p5 : Grid := [[19942,69720,18600,1800,60],[-117110,-74280,-31800,-5400,-300],[-92070,48240,34200,9000,900],[-71340,-16320,-21600,-6000,-1800],[-157040,5280,9600,2400,2400],[-10,-1694834,348600,-30600,-1860],[-19829510,9708720,-1767000,121800,-300],[-4,-33528742,4224000,-250800,3000],[-123879920,45858240,-6146400,331200,-4800]]
set_option maxHeartbeats 3000000 in
def c5 : Grid := [[1,1,2,3,5,7,10,13,18,23,30,37,47,57,70,84,101,119,141,164,192,221,255,291,333,377,427,480,540,603,674,748,831,918,1014,1115,1226,1342,1469,1602,1747,1898,2062,2233],[0,-1,-2,-4,-7,-12,-18,-27,-38,-53,-71,-94,-121,-155,-194,-241,-295,-359,-431,-515,-609,-717,-837,-973,-1123,-1292,-1477,-1683,-1908,-2157,-2427,-2724,-3045,-3396,-3774,-4185,-4626,-5104,-5615,-6166,-6754,-7386,-8058,-8778],[0,1,2,5,9,17,27,43,63,92,127,174,230,302,386,490,610,755,920,1115,1335,1591,1877,2205,2569,2982,3437,3948,4508,5132,5812,6564,7380,8277,9246,10305,11445,12685,14015,15455,16995,18656,20427,22330],[0,0,-1,-3,-7,-14,-26,-43,-69,-104,-152,-214,-295,-395,-521,-673,-858,-1077,-1338,-1641,-1996,-2403,-2872,-3404,-4010,-4690,-5457,-6311,-7265,-8320,-9490,-10775,-12191,-13738,-15432,-17274,-19281,-21453,-23809,-26349,-29092,-32039,-35210,-38605],[0,0,1,2,6,12,24,41,69,106,160,229,322,437,585,763,984,1245,1560,1926,2359,2855,3432,4086,4836,5678,6633,7696,8890,10210,11680,13295,15081,17032,19176,21507,24054,26811,29809,33041,36540,40299,44352,48692],[0,0,0,-1,-3,-8,-18,-35,-61,-101,-156,-231,-329,-455,-611,-806,-1039,-1320,-1651,-2041,-2491,-3013,-3607,-4286,-5051,-5915,-6878,-7957,-9150,-10474,-11930,-13534,-15286,-17206,-19292,-21565,-24024,-26690,-29562,-32664,-35993,-39573,-43404,-47510],[0,0,0,0,0,2,6,17,35,67,113,181,270,389,536,721,941,1206,1513,1873,2281,2749,3272,3862,4513,5238,6030,6903,7849,8882,9994,11200,12490,13880,15360,16946,18627,20420,22313,24324,26440,28679,31028,33506],[0,0,0,0,0,0,-1,-4,-13,-30,-61,-109,-179,-274,-399,-555,-747,-975,-1243,-1550,-1900,-2290,-2724,-3198,-3715,-4270,-4866,-5496,-6163,-6859,-7586,-8335,-9108,-9894,-10695,-11499,-12307,-13106,-13897,-14665,-15411,-16119,-16789,-17404],[0,0,0,0,0,0,0,0,2,7,20,43,83,140,220,324,455,612,799,1012,1253,1519,1809,2118,2446,2785,3133,3483,3830,4165,4484,4775,5032,5244,5402,5493,5509,5434,5258,4966,4545,3978,3253,2350]]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem grid5 : validGrid (tensor 5) g5 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem tails5 : verifyEnvelope [10, 12, 3, 2, 1] 16 172800 g5 p5 c5 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cones5 : (List.range 5).all (fun r => verifyBoxes p5 (r+4)) = true := by decide +kernel
theorem grade5 : grade 5 := by
  exact grade_ok 5 [10, 12, 3, 2, 1] 16 172800 g5 p5 c5 (by decide) rfl
    (by simp [admiss]) (by decide) grid5 (by decide) tails5 cones5
set_option maxHeartbeats 3000000 in
def g6 : Grid := [[1],[0,-1,-1,-1,-1,-1,-1],[0,1,1,2,2,3,3,3,2,2,1,1],[0,0,-1,-2,-3,-4,-6,-6,-6,-6,-5,-4,-3,-2,-1,-1],[0,0,1,1,3,4,7,8,10,10,11,9,7,5,4,2,1,0,1],[0,0,0,-1,-2,-4,-6,-11,-13,-15,-16,-16,-13,-8,-5,-2,1,4,3,3,2,2,1],[0,0,0,0,0,2,4,8,13,20,22,26,25,20,11,4,-5,-13,-17,-17,-16,-13,-10,-6,-4,-2,-1],[0,0,0,0,0,0,-1,-3,-7,-13,-22,-29,-36,-37,-33,-21,-7,10,26,36,41,39,36,27,20,13,8,4,2,1],[0,0,0,0,0,0,0,0,2,4,11,18,30,39,45,43,34,15,-9,-32,-51,-62,-65,-59,-48,-37,-25,-16,-9,-5,-2,-1],[0,0,0,0,0,0,0,0,0,-1,-2,-7,-14,-25,-36,-45,-45,-38,-18,11,40,64,80,85,75,60,43,29,15,8,4,2,1],[0,0,0,0,0,0,0,0,0,0,0,1,3,10,18,33,42,48,39,18,-17,-56,-89,-110,-112,-97,-70,-43,-19,-2,5,6,4,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-9,-23,-36,-48,-48,-30,7,57,107,145,157,143,107,64,22,-7,-20,-21,-16,-9,-4,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,8,22,34,46,41,18,-29,-86,-143,-178,-185,-160,-113,-60,-14,13,23,21,13,6,2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-8,-16,-28,-32,-24,5,52,105,152,178,177,145,100,52,16,-6,-13,-9,-4,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,12,18,13,-3,-39,-81,-126,-154,-163,-142,-106,-62,-25,0,10,8,4,0,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-4,-11,-8,2,29,69,112,148,162,151,113,67,19,-12,-27,-26,-16,-7,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,6,2,-14,-45,-85,-129,-158,-167,-145,-104,-50,-4,28,39,35,23,10,3],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-1,5,23,50,86,120,143,146,126,90,46,9,-17,-26,-24,-15,-7,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-11,-27,-49,-76,-98,-110,-107,-91,-63,-35,-11,3,9,8,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,18,33,53,70,81,81,69,50,27,9,-4,-7,-7,-3,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-5,-11,-23,-36,-51,-60,-64,-58,-45,-27,-10,3,11,12,10,6,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,10,20,32,44,54,58,53,42,26,10,-3,-10,-12,-10,-6,-3,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-3,-10,-17,-27,-35,-41,-40,-35,-26,-16,-7,-1,1,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,3,5,9,13,17,19,20,19,16,12,8,5,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-4,-8,-11,-15,-16,-15,-10,-6,-1,2,4,3,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,5,8,9,11,11,8,4,1,0,-2,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-3,-3,-5,-6,-6,-6,-6,-6,-4,-3,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,4,4,3,2,1],[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1]]
set_option maxHeartbeats 3000000 in
def p6 : Grid := [[-328545,1724450,534300,61600,3150,60],[-3331020,-2286900,-892800,-159600,-12600,-360],[-4015305,1105650,966600,243600,28350,1260],[-3644400,-897700,-596400,-212000,-36000,-3000],[-12187710,-1301400,178200,175200,29700,5040],[-22449480,11512800,-4291200,614400,-68400,-5760],[-33,-241658754,44012382,-5414400,280350,3060],[-2089697520,988213500,-189730800,17942400,-741600,3240],[-50,-3575245100,409669825,-35892000,1300500,-10800]]
set_option maxHeartbeats 3000000 in
def c6 : Grid := [[1,1,2,3,5,7,11,14,20,26,35,44,58,71,90,110,136,163,199,235,282,331,391,454,532,612,709,811,931,1057,1206,1360,1540,1729,1945,2172,2432,2702,3009,3331,3692,4070,4494,4935,5427,5942,6510,7104,7760,8442],[0,-1,-2,-4,-7,-12,-19,-29,-42,-60,-83,-113,-150,-197,-254,-324,-408,-509,-628,-769,-933,-1125,-1346,-1601,-1892,-2225,-2602,-3029,-3509,-4049,-4652,-5326,-6074,-6905,-7823,-8837,-9952,-11178,-12520,-13989,-15591,-17338,-19236,-21298,-23531,-25949,-28560,-31378,-34412,-37678],[0,1,2,5,9,17,28,46,69,104,148,210,286,388,511,670,859,1096,1374,1715,2110,2586,3132,3779,4515,5376,6348,7472,8732,10175,11783,13609,15632,17912,20426,23240,26329,29766,33523,37681,42209,47196,52608,58542,64961,71971,79532,87758,96606,106200],[0,0,-1,-3,-7,-14,-27,-46,-76,-119,-180,-263,-376,-522,-713,-955,-1259,-1635,-2099,-2659,-3336,-4143,-5100,-6225,-7544,-9073,-10845,-12882,-15215,-17873,-20895,-24307,-28156,-32476,-37312,-42706,-48712,-55369,-62741,-70876,-79835,-89676,-100471,-112274,-125168,-139218,-154504,-171102,-189104,-208582],[0,0,1,2,6,12,25,44,77,123,195,291,428,606,848,1152,1549,2037,2655,3401,4322,5416,6741,8294,10143,12286,14803,17690,21041,24852,29230,34171,39796,46101,53224,61159,70060,79922,90917,103038,116476,131224,147492,165273,184797,206056,229303,254528,282006,311728],[0,0,0,-1,-3,-8,-17,-36,-65,-113,-184,-290,-436,-639,-907,-1263,-1717,-2296,-3016,-3911,-4999,-6320,-7899,-9783,-12001,-14608,-17639,-21158,-25206,-29854,-35152,-41181,-47996,-55688,-64322,-73999,-84791,-96810,-110138,-124899,-141184,-159127,-178831,-200444,-224077,-249891,-278010,-308608,-341820,-377834],[0,0,0,0,0,2,6,16,35,71,126,217,348,538,796,1150,1606,2202,2947,3884,5026,6427,8094,10097,12446,15214,18416,22141,26395,31285,36820,43113,50177,58143,67013,76941,87932,100144,113587,128443,144707,162586,182078,203397,226546,251764,279037,308634,340544,375042],[0,0,0,0,0,0,-1,-4,-12,-29,-63,-120,-215,-358,-569,-862,-1265,-1793,-2480,-3346,-4429,-5752,-7359,-9274,-11547,-14205,-17301,-20864,-24953,-29597,-34859,-40771,-47398,-54773,-62966,-72009,-81976,-92900,-104856,-117878,-132045,-147389,-163991,-181884,-201150,-221821,-243982,-267662,-292948,-319869],[0,0,0,0,0,0,0,0,2,6,19,43,92,172,303,495,777,1159,1677,2344,3201,4260,5569,7137,9018,11218,13794,16748,20143,23972,28302,33120,38495,44404,50920,58008,65744,74081,83095,92726,103053,113998,125641,137889,150821,164325,178481,193156,208430,224149]]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem grid6 : validGrid (tensor 6) g6 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem tails6 : verifyEnvelope [6, 10, 12, 3, 2, 1] 16 5184000 g6 p6 c6 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cones6 : (List.range 5).all (fun r => verifyBoxes p6 (r+4)) = true := by decide +kernel
theorem grade6 : grade 6 := by
  exact grade_ok 6 [6, 10, 12, 3, 2, 1] 16 5184000 g6 p6 c6 (by decide) rfl
    (by simp [admiss]) (by decide) grid6 (by decide) tails6 cones6
set_option maxHeartbeats 3000000 in
def g7 : Grid := [[1],[0,-1,-1,-1,-1,-1,-1,-1],[0,1,1,2,2,3,3,4,3,3,2,2,1,1],[0,0,-1,-2,-3,-4,-6,-7,-8,-8,-8,-7,-7,-5,-4,-3,-2,-1,-1],[0,0,1,1,3,4,7,9,12,13,16,15,16,14,12,9,8,5,4,2,1,1,1],[0,0,0,-1,-2,-4,-6,-10,-15,-19,-22,-25,-26,-27,-23,-19,-15,-11,-6,-3,1,1,2,2,2,1,1],[0,0,0,0,0,2,4,8,12,21,27,35,39,44,43,40,30,22,11,1,-10,-15,-18,-19,-18,-16,-12,-8,-6,-4,-2,-1],[0,0,0,0,0,0,-1,-3,-7,-12,-22,-33,-45,-56,-65,-68,-66,-54,-38,-18,5,26,42,54,58,58,53,44,34,27,18,12,7,4,2,1],[0,0,0,0,0,0,0,0,2,4,10,18,32,46,65,79,92,93,86,66,38,1,-34,-68,-94,-109,-115,-109,-97,-82,-65,-47,-34,-22,-14,-8,-4,-2,-1],[0,0,0,0,0,0,0,0,0,-1,-2,-6,-13,-25,-41,-62,-82,-101,-111,-109,-91,-58,-13,38,89,132,161,173,170,155,131,103,77,54,37,23,14,8,5,2,1],[0,0,0,0,0,0,0,0,0,0,0,1,2,8,16,32,51,78,100,121,124,111,74,20,-49,-120,-185,-229,-247,-245,-218,-179,-132,-89,-54,-31,-12,-4,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-6,-17,-34,-60,-89,-119,-137,-137,-106,-47,39,139,238,316,360,365,331,269,191,114,51,6,-21,-30,-28,-21,-13,-8,-3,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,15,30,59,91,126,145,142,100,22,-94,-224,-350,-446,-493,-485,-423,-326,-213,-107,-21,32,58,60,50,35,20,10,4,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-10,-25,-49,-82,-113,-134,-125,-79,12,139,286,424,528,573,555,479,362,231,112,21,-34,-57,-57,-43,-26,-14,-6,-2],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,19,38,67,91,104,86,31,-69,-200,-348,-478,-567,-595,-558,-464,-337,-205,-92,-12,33,45,37,22,9,2,-2,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-5,-13,-30,-53,-72,-73,-45,25,135,277,423,545,612,613,541,419,271,132,21,-46,-71,-63,-42,-19,-3,5,6,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,7,22,39,54,51,17,-61,-179,-331,-483,-607,-670,-654,-562,-414,-239,-77,46,115,133,116,80,42,15,1,-2,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-3,-11,-25,-34,-29,4,77,191,334,486,609,676,668,582,434,258,87,-45,-126,-153,-139,-102,-61,-28,-10,-1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,5,12,15,6,-27,-91,-189,-311,-439,-545,-605,-602,-533,-411,-262,-116,3,78,109,104,79,48,23,7,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-3,0,14,50,110,194,295,393,470,507,490,423,320,198,85,-3,-54,-71,-63,-43,-20,-4,4,4,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-7,-26,-61,-119,-194,-279,-358,-414,-430,-402,-331,-231,-124,-28,40,75,79,63,37,15,-1,-7,-7,-4,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,8,25,59,110,179,254,325,373,387,359,294,201,101,11,-55,-89,-95,-80,-55,-30,-12,-1,2,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-8,-22,-51,-93,-148,-209,-266,-305,-320,-301,-253,-185,-107,-35,20,54,66,61,48,31,17,8,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,6,17,36,65,103,146,187,219,233,227,200,156,105,55,13,-14,-28,-30,-24,-16,-9,-3,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-4,-12,-27,-50,-79,-111,-140,-160,-165,-154,-128,-93,-55,-22,2,14,17,13,7,1,-2,-3,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,6,15,28,46,67,87,102,108,106,93,73,49,26,7,-5,-13,-14,-12,-9,-6,-3,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-6,-11,-19,-32,-47,-62,-75,-85,-89,-84,-71,-53,-33,-13,4,15,19,19,16,11,6,3,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,5,12,22,33,45,56,64,65,59,49,36,22,9,0,-4,-5,-5,-3,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-3,-6,-9,-14,-19,-24,-27,-29,-29,-28,-24,-20,-15,-11,-7,-4,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,4,8,12,16,20,22,21,17,12,7,2,-2,-4,-4,-3,-2,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-2,-5,-8,-11,-12,-14,-14,-11,-7,-3,0,1,3,3,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,4,6,7,7,7,7,7,7,5,4,3,2,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-2,-3,-4,-5,-5,-5,-4,-3,-2,-1],[],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,-1,-1,-1,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1]]
set_option maxHeartbeats 3000000 in
def p7 : Grid := [[395160350,567131880,156516780,18933600,1161300,35280,420],[-826133210,-637970760,-248443860,-45276000,-4071900,-176400,-2940],[-830570440,412075440,281850240,67502400,8173200,493920,11760],[-934489780,-252572460,-171648960,-60093600,-9996000,-864360,-32340],[-2503011910,-201179580,90743520,43629600,9804900,1040760,64680],[-2101577170,-384560820,113431080,-60916800,-867300,-1464120,-94080],[-28482114360,18179254800,-5584471200,882352800,-79732800,4233600,88200],[-14,-234097601328,41560752276,-5308934400,372630300,-12489120,-18060],[-1870227623670,841641766560,-161647225740,16831029600,-976594500,26883360,-114660]]
set_option maxHeartbeats 3000000 in
def c7 : Grid := [[1,1,2,3,5,7,11,15,21,28,38,49,65,82,105,131,164,201,248,300,364,436,522,618,733,860,1009,1175,1367,1579,1824,2093,2400,2738,3120,3539,4011,4526,5102,5731,6430,7190,8033,8946,9953,11044,12241,13534,14950,16475,18138,19928,21873,23961,26226,28652,31275,34082,37108,40340,43819,47527,51508,55748,60289,65117,70281,75762,81612,87816,94425,101423,108869,116742,125104,133939,143307,153192,163662,174696,186366,198655,211634,225286,239691,254826,270775,287521,305146,323633],[0,-1,-2,-4,-7,-12,-19,-30,-44,-64,-90,-125,-169,-227,-298,-388,-498,-634,-797,-996,-1231,-1513,-1844,-2235,-2689,-3221,-3833,-4542,-5353,-6284,-7341,-8547,-9907,-11447,-13176,-15121,-17293,-19725,-22427,-25436,-28767,-32459,-36529,-41023,-45958,-51385,-57327,-63837,-70941,-78701,-87143,-96335,-106310,-117139,-128859,-141551,-155253,-170053,-185997,-203177,-221644,-241502,-262803,-285659,-310132,-336339,-364348,-394289,-426232,-460317,-496625,-535302,-576436,-620188,-666649,-715991,-768318,-823809,-882576,-944815,-1010642,-1080266,-1153817,-1231512,-1313491,-1399990,-1491154,-1587233,-1688388,-1794879],[0,1,2,5,9,17,28,47,72,110,160,231,322,446,601,804,1055,1374,1762,2245,2824,3531,4370,5378,6561,7965,9597,11511,13719,16282,19216,22594,26434,30820,35777,41399,47717,54840,62803,71729,81663,92741,105016,118643,133681,150303,168581,188704,210755,234946,261369,290258,321721,356012,393253,433726,477565,525078,576419,631920,691753,756283,825697,900391,980576,1066677,1158927,1257789,1363515,1476604,1597337,1726247,1863641,2010096,2165942,2331798,2508028,2695290,2893979,3104803,3328185,3564881,3815353,4080402,4360526,4656583,4969104,5299001,5646850,6013614],[0,0,-1,-3,-7,-14,-27,-47,-79,-126,-195,-291,-426,-606,-848,-1163,-1572,-2091,-2750,-3568,-4584,-5826,-7341,-9165,-11359,-13966,-17061,-20701,-24973,-29947,-35731,-42406,-50100,-58914,-68994,-80460,-93486,-108209,-124830,-143513,-164484,-187933,-214123,-243267,-275663,-311560,-351289,-395133,-443469,-496611,-554981,-618938,-688946,-765407,-848842,-939693,-1038536,-1145869,-1262320,-1388440,-1524926,-1672379,-1831563,-2003146,-2187955,-2386723,-2600359,-2829657,-3075605,-3339077,-3621137,-3922736,-4245034,-4589055,-4956052,-5347143,-5763670,-6206842,-6678112,-7178775,-7710392,-8274367,-8872365,-9505895,-10176749,-10886537,-11637175,-12430398,-13268241,-14152560],[0,0,1,2,6,12,25,45,80,131,212,325,491,716,1028,1438,1987,2690,3601,4745,6190,7972,10180,12859,16121,20029,24717,30267,36845,44550,53582,64068,76241,90257,106394,124835,145906,169830,196978,227615,262173,300956,344459,393040,447255,507519,574466,648564,730528,820897,920464,1029842,1149922,1281386,1425226,1582214,1753440,1939769,2142410,2362316,2600820,2858986,3138266,3439838,3765298,4115933,4493487,4899381,5335502,5803409,6305159,6842443,7417493,8032159,8688842,9389556,10136901,10933048,11780800,12682515,13641194,14659387,15740324,16886739,18102097,19389349,20752188,22193787,23718101,25328517],[0,0,0,-1,-3,-8,-17,-35,-66,-117,-196,-317,-493,-747,-1098,-1580,-2224,-3077,-4182,-5605,-7404,-9666,-12470,-15928,-20141,-25253,-31391,-38734,-47444,-57737,-69811,-83932,-100338,-119346,-141244,-166405,-195171,-227983,-265240,-307454,-355095,-408751,-468965,-536417,-611727,-695669,-788957,-892465,-1007004,-1133564,-1273057,-1426595,-1595210,-1780140,-1982539,-2203792,-2445182,-2708244,-2994410,-3305371,-3642712,-4008303,-4403887,-4831518,-5293120,-5790936,-6327076,-6903998,-7524004,-8189770,-8903815,-9669042,-10488192,-11364421,-12300697,-13300435,-14366860,-15503652,-16714297,-18002770,-19372825,-20828738,-22374561,-24014879,-25754047,-27596990,-29548374,-31613471,-33797291,-36105459],[0,0,0,0,0,2,6,16,34,71,130,230,381,613,944,1419,2066,2951,4117,5651,7614,10125,13264,17182,21989,27872,34972,43523,53698,65783,79995,96672,116079,138622,164614,194530,228748,267817,312180,362476,419215,483131,554820,635110,724686,824493,935305,1058186,1194021,1343997,1509111,1690695,1889861,2108090,2346633,2607120,2890944,3199914,3535564,3899883,4294575,4721813,5183473,5681939,6219261,6798039,7420527,8089542,8807544,9577602,10402382,11285206,12228982,13237288,14313275,15460811,16683292,17984882,19369257,20840877,22403701,24062526,25821595,27686042,29660435,31750249,33960378,36296679,38764373,41369704],[0,0,0,0,0,0,-1,-4,-12,-28,-62,-122,-225,-390,-647,-1027,-1579,-2350,-3411,-4833,-6711,-9142,-12256,-16177,-21071,-27100,-34469,-43379,-54085,-66826,-81911,-99632,-120348,-144405,-172230,-204220,-240870,-282645,-330107,-383789,-444337,-512348,-588555,-673638,-768410,-873636,-990232,-1119040,-1261079,-1417291,-1588792,-1776625,-1982026,-2206129,-2450293,-2715769,-3004028,-3316438,-3654611,-4020021,-4414420,-4839417,-5296894,-5788595,-6316560,-6882655,-7489082,-8137859,-8831334,-9571678,-10361420,-11202868,-12098731,-13051489,-14064016,-15138964,-16279407,-17488151,-18768472,-20123367,-21556295,-23070444,-24669496,-26356810,-28136290,-30011506,-31986566,-34065251,-36251912,-38550519],[0,0,0,0,0,0,0,0,2,6,18,42,92,178,329,566,937,1480,2267,3358,4855,6842,9458,12816,17092,22434,29061,37156,46986,58771,72827,89418,108910,131608,157936,188241,223001,262612,307607,358426,415664,479803,551496,631275,719847,817787,925866,1044698,1175109,1317760,1473529,1643115,1827456,2027282,2243582,2477127,2728949,2999848,3290910,3602955,3937110,4294225,4675460,5081681,5514090,5973558,6461316,6978251,7525610,8104279,8715534,9360247,10039705,10754777,11506748,12296466,13125225,13993836,14903584,15855255,16850108,17888883,18972827,20102616,21279462,22503990,23777360,25100123,26473399,27897644]]
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem grid7 : validGrid (tensor 7) g7 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem tails7 : verifyEnvelope [28, 6, 30, 4, 3, 2, 1] 16 1524096000 g7 p7 c7 = true := by decide +kernel
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4096 in
theorem cones7 : (List.range 5).all (fun r => verifyBoxes p7 (r+4)) = true := by decide +kernel
theorem grade7 : grade 7 := by
  exact grade_ok 7 [28, 6, 30, 4, 3, 2, 1] 16 1524096000 g7 p7 c7 (by decide) rfl
    (by simp [admiss]) (by decide) grid7 (by decide) tails7 cones7

end SmallCert
open Finset Polynomial OMA.S_mo_85863 SmallCert

theorem small (n k i : ℕ) (hn : 3 ≤ n) (hk : 0 < k) (_a : n+5*k < i)
    (_b : i+2*k < n*(n+4*k)) (_c : i+n < n*(n+4*k))
    (lo : 3*n+4*k < i+2) (hi : i+1 < 4*n+8*k)
    (hn7 : n ≤ 7) (hk28 : 28 ≤ k) :
    0 ≤ (∑ a ∈ range (n+1), ∑ p ∈ range (n-a+1),
      ((X^(2*a*(a+2*k)+p*(p+2*(a+k))) * qbinom (a+k) k *
        qbinom (n+k-(a+p)) (a+k) * qbinom (n+3*k) p) -
       (X^((2*a*(a+2*k)+p*(p+2*(a+k)))+(2*n+4*k)) * qbinom (a+k) k *
        qbinom (n+k-(a+p+1)) (a+k) * qbinom k 1 * qbinom (n+3*k-1) p))).coeff i := by
  have h : grade n := by
    interval_cases n
    · exact grade3
    · exact grade4
    · exact grade5
    · exact grade6
    · exact grade7
  have e := combine_ok n k (tensor n)
  rw [eval_tensor n k hk, ←front_coeff] at e
  rw [←front_inj n e]
  exact h k i hk28 (by omega) hi
end Zudilin


theorem OMA.solution : OMA.R_mo_85863_R1_H2_R1_H2_R1.H1 := by
  intro n k i hn hk lo hi hi' hl hu
  by_cases small : n ≤ 7
  · by_cases short : k ≤ 27
    · exact Zudilin.bounded n k i hn hk lo hi hi' hl hu (Or.inr ⟨small,short⟩)
    exact Zudilin.small n k i hn hk lo hi hi' hl hu small (by omega)
  by_cases large : 10 ≤ n ∨ 3 ≤ k
  · exact Zudilin.Wire.large_band n k i hk (by omega) large hu
  exact Zudilin.bounded n k i hn hk lo hi hi' hl hu (Or.inl (by omega))

