import OMAStatements.S_oeis_a393111_c2

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A393111
-- The mirror construction proves a(n)^2 < 10 * 2^n for every n.
-- For separation, k is the number of digits reflected. The prefix q has
-- k digits for an even length and k+1 digits for an odd length.
-- Only the quotient and its immediate neighbours require a lower bound.

namespace OMA.R_oeis_a393111_c2_R1

open OMA.S_oeis_a393111_c2

-- Same block: a test on just the leading and trailing digits of 2^n.
def H1 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ,
    let q := 2^n / 10^k
    k ≤ (Nat.digits 10 q).length → (Nat.digits 10 q).length ≤ k+1 →
    (2:ℝ)^((n:ℝ)/2-C*Real.log n) ≤ (Nat.dist (2^n) (Nat.ofDigits 10 (((Nat.digits 10 q).reverse.take k) ++ Nat.digits 10 q)) : ℝ)

-- A carry or borrow into the prefix. At most two q per k.
def H2 : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 4 ≤ n → ∀ k q : ℕ,
    Nat.dist (2^n / 10^k) q = 1 →
    k ≤ (Nat.digits 10 q).length → (Nat.digits 10 q).length ≤ k+1 →
    (2:ℝ)^((n:ℝ)/2-C*Real.log n) ≤ (Nat.dist (2^n) (Nat.ofDigits 10 (((Nat.digits 10 q).reverse.take k) ++ Nat.digits 10 q)) : ℝ)

theorem mirror_list (L : List ℕ) (k : ℕ) (hk : k ≤ L.length) (hh : L.length ≤ k+1) :
    (L.reverse.take k ++ L).Palindrome := by
  have split := List.take_append_drop k L.reverse
  have eq : L = (L.reverse.drop k).reverse ++ (L.reverse.take k).reverse := by
    simpa only [List.reverse_append, List.reverse_reverse] using (congrArg List.reverse split).symm
  have short : (L.reverse.drop k).length ≤ 1 := by simp; omega
  generalize L.reverse.take k = A at eq ⊢
  generalize L.reverse.drop k = B at eq short
  have mid : B.reverse = B := by
    match B with
    | [] => rfl
    | [_] => rfl
    | _::_::_ => simp at short
  rw [eq, mid]
  apply List.Palindrome.of_reverse_eq
  simp [mid, List.append_assoc]

-- Split x into k low digits D and its ordinary decimal prefix Q.
theorem decimal_parts (x : ℕ) (hx : x ≠ 0) :
    ∃ (k : ℕ) (D Q : List ℕ),
      Nat.digits 10 x = D ++ Q ∧ D.length = k ∧
      k ≤ Q.length ∧ Q.length ≤ k+1 ∧ Q ≠ [] ∧
      (∀ d ∈ D ++ Q, d < 10) ∧ (∀ h : Q ≠ [], Q.getLast h ≠ 0) ∧
      x = Nat.ofDigits 10 D + 10^k * Nat.ofDigits 10 Q := by
  let L := Nat.digits 10 x
  let k := L.length / 2
  have hL : 0 < L.length := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hx)
  have hk : k ≤ L.length := by unfold k; omega
  have hD : (L.take k).length = k := by simp [hk]
  have hQ : (L.drop k).length = L.length - k := by simp
  have pos : L.drop k ≠ [] := by
    apply List.length_pos_iff.mp
    unfold k at *
    omega
  refine ⟨k,L.take k,L.drop k,(List.take_append_drop k L).symm,hD,?_,?_,pos,?_,?_,?_⟩
  · unfold k at *
    omega
  · unfold k at *
    omega
  · rw [List.take_append_drop]
    exact fun _ hd => Nat.digits_lt_base (by decide) hd
  · intro h
    rw [List.getLast_drop]
    exact Nat.getLast_digit_ne_zero 10 hx
  · have he := congrArg (Nat.ofDigits 10) (List.take_append_drop k L)
    rw [Nat.ofDigits_append, hD, show L = Nat.digits 10 x from rfl, Nat.ofDigits_digits] at he
    exact he.symm

theorem mirror_bound (x : ℕ) (hx : x ≠ 0) :
    ∃ m : ℕ, (Nat.digits 10 m).Palindrome ∧ (Nat.dist x m)^2 < 10*x := by
  obtain ⟨k,D,Q,hL,hd,hk,hh,hq,hval,hend,he⟩ := decimal_parts x hx
  let R := Q.reverse.take k
  have hr : R.length = k := by simp [R,hk]
  have hQ : ∀ d ∈ Q, d < 10 := fun d h => hval d (by simp [h])
  have hR : ∀ d ∈ R, d < 10 := by
    intro d h
    exact hQ d (List.mem_reverse.mp (List.mem_of_mem_take h))
  have dig : Nat.digits 10 (Nat.ofDigits 10 (R ++ Q)) = R ++ Q := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro d h
      exact (List.mem_append.mp h).elim (hR d) (hQ d)
    · intro h
      rw [List.getLast_append_of_ne_nil h hq]
      exact hend hq
  refine ⟨Nat.ofDigits 10 (R ++ Q), by rw [dig]; exact mirror_list Q k hk hh, ?_⟩
  have h1 := Nat.ofDigits_lt_base_pow_length (l := D) (b := 10) (by decide)
    (fun d h => hval d (by simp [h]))
  have h2 := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hR
  rw [hd] at h1
  rw [hr] at h2
  have near : Nat.dist x (Nat.ofDigits 10 (R ++ Q)) < 10^k := by
    rw [Nat.ofDigits_append, hr, Nat.dist]
    omega
  apply lt_of_lt_of_le (Nat.pow_lt_pow_left near (by decide : 2 ≠ 0))
  rw [← pow_mul]
  refine le_trans ?_ (Nat.base_pow_length_digits_le 10 x (by decide) hx)
  apply Nat.pow_le_pow_right (by decide)
  rw [hL, List.length_append, hd]
  omega

theorem upper_sq (n : ℕ) : (a n)^2 < 10 * 2^n := by
  obtain ⟨m,hm,hb⟩ := mirror_bound (2^n) (by positivity)
  have h : a n ≤ Nat.dist (2^n) m := Nat.sInf_le ⟨m,hm,rfl⟩
  exact lt_of_le_of_lt (Nat.pow_le_pow_left h 2) hb

theorem prefix_of_palindrome (m : ℕ) (hm : m ≠ 0) (hp : (Nat.digits 10 m).Palindrome) :
    ∃ k q : ℕ, k ≤ (Nat.digits 10 q).length ∧ (Nat.digits 10 q).length ≤ k+1 ∧
      m = Nat.ofDigits 10 (((Nat.digits 10 q).reverse.take k) ++ Nat.digits 10 q) ∧ m / 10^k = q ∧ m < 10*(10^k)^2 := by
  obtain ⟨k,D,Q,hL,hd,hk,hh,_,hval,hend,he⟩ := decimal_parts m hm
  let q := Nat.ofDigits 10 Q
  have hq : Nat.digits 10 q = Q :=
    Nat.digits_ofDigits _ (by decide) Q (fun d h => hval d (by simp [h])) hend
  have hrev := hp.reverse_eq
  rw [hL,List.reverse_append] at hrev
  have hD : Q.reverse.take k = D := by
    have h := congrArg (List.take k) hrev
    rw [List.take_append_of_le_length (by simpa using hk),
        List.take_append_of_le_length (by omega), ← hd, List.take_length] at h
    rwa [hd] at h
  refine ⟨k,q,by rwa [hq],by rwa [hq],?_,?_,?_⟩
  · rw [hq,hD,← hL,Nat.ofDigits_digits]
  · have lo := Nat.ofDigits_lt_base_pow_length (l := D) (b := 10) (by decide)
      (fun d h => hval d (by simp [h]))
    rw [hd] at lo
    apply Nat.div_eq_of_lt_le
    · rw [he, Nat.mul_comm q]
      exact Nat.le_add_left _ _
    · rw [he, Nat.add_mul,Nat.one_mul,Nat.mul_comm q, Nat.add_comm (Nat.ofDigits 10 D)]
      exact Nat.add_lt_add_left lo _
  · have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) hval
    rw [← hL,Nat.ofDigits_digits] at h
    refine lt_of_lt_of_le h ?_
    rw [← pow_mul, Nat.mul_comm 10, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [hL,List.length_append,hd]
    omega

theorem quotient_close (x y P : ℕ) (h : Nat.dist x y < P) :
    Nat.dist (x / P) (y / P) ≤ 1 := by
  have hp : 0 < P := by omega
  have aux (a b : ℕ) (h : a < b + P) : a / P ≤ b / P + 1 := by
    have j : a / P ≤ (b+P) / P := Nat.div_le_div_right (by omega)
    rwa [Nat.add_div_right b hp] at j
  unfold Nat.dist at *
  have := aux x y (by omega)
  have := aux y x (by omega)
  omega

-- A width P which is no larger than the error needs no Diophantine estimate.
theorem far_sq (x m P : ℕ) (hm : m < 10*P^2) (hp : P ≤ Nat.dist x m) :
    x ≤ 16*(Nat.dist x m)^2 := by
  have h : x ≤ m + Nat.dist x m := by unfold Nat.dist; omega
  have h2 := Nat.pow_le_pow_left hp 2
  have h3 : Nat.dist x m ≤ (Nat.dist x m)^2 := Nat.le_self_pow (by decide) _
  omega

theorem half_pow (n : ℕ) : ((2:ℝ)^((n:ℝ)/2))^2 = (2:ℝ)^n := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

theorem upper_real (n : ℕ) : (a n : ℝ) ≤ (2:ℝ)^((n:ℝ)/2+2) := by
  have h : (a n : ℝ)^2 < 10 * (2:ℝ)^n := by exact_mod_cast upper_sq n
  have sq := half_pow n
  rw [Real.rpow_add (by norm_num)]
  norm_num
  nlinarith [show (0:ℝ) < 2^n by positivity, show (0:ℝ) ≤ 2^((n:ℝ)/2) by positivity]

theorem far_real (n d : ℕ) (h : 2^n ≤ 16*d^2) :
    (2:ℝ)^((n:ℝ)/2-2) ≤ (d:ℝ) := by
  have hd : (2:ℝ)^n ≤ 16*(d:ℝ)^2 := by exact_mod_cast h
  have sq := half_pow n
  rw [Real.rpow_sub (by norm_num)]
  norm_num
  nlinarith [show (0:ℝ) ≤ (d:ℝ) by positivity, show (0:ℝ) ≤ 2^((n:ℝ)/2) by positivity]

theorem local_lower (c b : ℝ)
    (hc : ∀ n : ℕ, 4 ≤ n → ∀ k : ℕ,
      let q := 2^n / 10^k
      k ≤ (Nat.digits 10 q).length → (Nat.digits 10 q).length ≤ k+1 →
      (2:ℝ)^((n:ℝ)/2-c*Real.log n) ≤ (Nat.dist (2^n) (Nat.ofDigits 10 (((Nat.digits 10 q).reverse.take k) ++ Nat.digits 10 q)) : ℝ))
    (hb : ∀ n : ℕ, 4 ≤ n → ∀ k q : ℕ, Nat.dist (2^n / 10^k) q = 1 →
      k ≤ (Nat.digits 10 q).length → (Nat.digits 10 q).length ≤ k+1 →
      (2:ℝ)^((n:ℝ)/2-b*Real.log n) ≤ (Nat.dist (2^n) (Nat.ofDigits 10 (((Nat.digits 10 q).reverse.take k) ++ Nat.digits 10 q)) : ℝ))
    (n : ℕ) (hn : 4 ≤ n) (m : ℕ) (hp : (Nat.digits 10 m).Palindrome) :
    (2:ℝ)^((n:ℝ)/2-max 2 (max (c*Real.log n) (b*Real.log n))) ≤ (Nat.dist (2^n) m : ℝ) := by
  have far (h : 2^n ≤ 16*(Nat.dist (2^n) m)^2) :
      (2:ℝ)^((n:ℝ)/2-max 2 (max (c*Real.log n) (b*Real.log n))) ≤ (Nat.dist (2^n) m : ℝ) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left (le_max_left _ _) _)) (far_real n _ h)
  by_cases hm : m = 0
  · subst m
    apply far
    simp [Nat.dist]
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) ((2:ℕ)^n)]
  obtain ⟨k,q,hlo,hhi,hmq,hdiv,hsize⟩ := prefix_of_palindrome m hm hp
  by_cases h : 10^k ≤ Nat.dist (2^n) m
  · exact far (far_sq _ _ _ hsize h)
  have close := quotient_close (2^n) m (10^k) (by omega)
  rw [hdiv] at close
  rw [hmq]
  by_cases hq : 2^n / 10^k = q
  · rw [← hq] at hlo hhi ⊢
    refine le_trans ?_ (hc n hn k hlo hhi)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left (le_trans (le_max_left _ _) (le_max_right _ _)) _)
  · have he : Nat.dist (2^n / 10^k) q = 1 := by unfold Nat.dist at *; omega
    refine le_trans ?_ (hb n hn k q he hlo hhi)
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left (le_trans (le_max_right _ _) (le_max_right _ _)) _)

theorem attained (n : ℕ) : ∃ m : ℕ,
    (Nat.digits 10 m).Palindrome ∧ Nat.dist (2^n) m = a n := by
  apply Nat.sInf_mem (s := {d : ℕ | ∃ m : ℕ, (Nat.digits 10 m).Palindrome ∧
    Nat.dist (2^n) m = d})
  exact ⟨_,0,by simp [List.Palindrome.iff_reverse_eq],rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a393111_c2.main := by
  rintro ⟨c,hc⟩ ⟨b,hb⟩
  let C := max (2 / Real.log 4) (max c b)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have big (n : ℕ) (hn : 4 ≤ n) :
      max 2 (max (c*Real.log n) (b*Real.log n)) ≤ C * Real.log n := by
    have hs : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have ht : (2:ℝ) / Real.log 4 ≤ C := le_max_left _ _
    have hc' : c ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hb' : b ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
    have h0 : 0 ≤ C := le_trans (by positivity) ht
    exact max_le (le_trans ((div_le_iff₀ h4).mp ht) (mul_le_mul_of_nonneg_left hs h0))
      (max_le (mul_le_mul_of_nonneg_right hc' (by linarith))
        (mul_le_mul_of_nonneg_right hb' (by linarith)))
  have lb (n : ℕ) (hn : 4 ≤ n) :
      (2:ℝ)^((n:ℝ)/2-C*Real.log n) ≤ (a n : ℝ) := by
    obtain ⟨m,hp,he⟩ := attained n
    rw [← he]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (sub_le_sub_left (big n hn) _)) (local_lower c b hc hb n hn m hp)
  refine ⟨⟨C,4,fun n hn => ⟨lb n hn,le_trans (upper_real n) ?_⟩⟩,?_⟩
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (add_le_add_right (le_trans (le_max_left _ _) (big n hn)) _)
  · intro n hn
    have ha : (0:ℝ) < a n := lt_of_lt_of_le (by positivity) (lb n hn)
    exact_mod_cast ha

end OMA.R_oeis_a393111_c2_R1
