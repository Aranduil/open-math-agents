import OMAReductions.R_oeis_a030547_R1_H2_R1

-- Reduction oeis-a030547.R1.H2.R1.H2.R1 of step oeis-a030547.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a030547_R1_H2_R1_H2_R1

open OMA.S_oeis_a030547

/-- A single decimal digit suffices when the leading digit is from 2 to 5
and the two end digits sum to less than ten. Positions count from the units. -/
def H1 : Prop :=
  ∀ k : ℕ, 1038 ≤ k → ∀ p : ℕ, let n := iterate k 196
    2 ≤ n / 10^p → n / 10^p ≤ 5 → n / 10^p + n % 10 < 10 →
      ∃ i : ℕ, 6 ≤ n / 10^i % 10 ∧ n / 10^i % 10 ≤ 8

/-- In the leading-one case look for an adjacent pair. Its less significant
digit lies between 6 and 8 and their sum is at least eleven. -/
def H2 : Prop :=
  ∀ k : ℕ, 1038 ≤ k → ∀ p : ℕ, let n := iterate k 196
    n / 10^p = 1 → n % 10 < 9 →
      ∃ i : ℕ, 6 ≤ n / 10^i % 10 ∧ n / 10^i % 10 ≤ 8 ∧
        11 ≤ n / 10^i % 10 + n / 10^(i+1) % 10

lemma tail_succ (k n : ℕ) : iterate (k+1) n = reverseThenAdd (iterate k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => exact ih (reverseThenAdd n)

set_option maxRecDepth 4000 in
lemma seed : iterate 15 196 = 454050344 := by decide +kernel


/- Check bounded blocks with their endpoints so the kernel need only
normalize one short trajectory at a time. -/
set_option maxRecDepth 7000 in
set_option maxHeartbeats 1600000 in
lemma first_terms : ∀ i < 1024, ¬ isDecimalPalindrome (iterate i (iterate 15 196)) := by
  let run (m : ℕ) : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool)
    (fun n => decide (n = m)) (fun _ recRun n =>
      if n = reverseDigits n then false else recRun (reverseThenAdd n))
  have run_next (m k n : ℕ) : run m (k+1) n =
      if n = reverseDigits n then false else run m k (reverseThenAdd n) := by rfl
  have attach (n m k b : ℕ) (h : run m k n = true)
      (tail : ∀ i < b, ¬ isDecimalPalindrome (iterate i m)) :
      ∀ i < k+b, ¬ isDecimalPalindrome (iterate i n) := by
    induction k generalizing n with
    | zero =>
      change decide (n = m) = true at h
      rw [of_decide_eq_true h, zero_add]
      exact tail
    | succ k ih =>
      rw [run_next] at h
      split at h
      · contradiction
      · rename_i hne
        rintro (_ | i) hi
        · intro hp
          apply hne
          unfold reverseDigits
          change Nat.digits 10 n = (Nat.digits 10 n).reverse at hp
          rw [← hp, Nat.ofDigits_digits]
        · exact ih (reverseThenAdd n) h i (by omega)
  rw [seed]
  refine attach 454050344
    7200248194449123205459539081187347712899449546023110444828321017
    128 896 (by decide +kernel) ?_
  refine attach 7200248194449123205459539081187347712899449546023110444828321017
    92522401002845208528321482860978168926613085751386907174959286057070869404759031572897078015827412393579155920009322628
    128 768 (by decide +kernel) ?_
  refine attach 92522401002845208528321482860978168926613085751386907174959286057070869404759031572897078015827412393579155920009322628
    370675723095082072633178304953599613134862905143295537592758417503234341075217911131268565862241108822570143432294823758394635603340410259531305996448413782336171181589238575963
    128 640 (by decide +kernel) ?_
  refine attach 370675723095082072633178304953599613134862905143295537592758417503234341075217911131268565862241108822570143432294823758394635603340410259531305996448413782336171181589238575963
    836739967367253958886501293932105256812101156481952270820409261497595019576392728080175287990804731843293667799207811897777282349237398090881481980728283676020594705053004118062260174652200217663501239293105677860451674759046637
    128 512 (by decide +kernel) ?_
  refine attach 836739967367253958886501293932105256812101156481952270820409261497595019576392728080175287990804731843293667799207811897777282349237398090881481980728283676020594705053004118062260174652200217663501239293105677860451674759046637
    1429831749188540009535824570967384798481857638170934873957063949393764934974598631586567660825904641988712772023511443857665652031389623239364462931336884131255476757344116420167317879246499529066656784047785480430567293850360759468528180747649174898474759174528625009945781957147834
    128 384 (by decide +kernel) ?_
  refine attach 1429831749188540009535824570967384798481857638170934873957063949393764934974598631586567660825904641988712772023511443857665652031389623239364462931336884131255476757344116420167317879246499529066656784047785480430567293850360759468528180747649174898474759174528625009945781957147834
    10512859594305965908096883755317885052953916894911547011833541655022106949198209061371821945389833556694627837474444801110329534223291685726670601709481297220142387560671647932410217030750071960666286860933224250329011095444736387265076553280934402182730609019019487112205560353392096462094897094482614788125583796809096586133859593149
    128 256 (by decide +kernel) ?_
  refine attach 10512859594305965908096883755317885052953916894911547011833541655022106949198209061371821945389833556694627837474444801110329534223291685726670601709481297220142387560671647932410217030750071960666286860933224250329011095444736387265076553280934402182730609019019487112205560353392096462094897094482614788125583796809096586133859593149
    108669318444957090238706989287529815622405113390033348514692853949911014854698407604478085550054531844229206921112766091230839910126686703206501014081044993947693865539741595382388280757996359085698279417359514804556828685829945108141010560229668673100903812228956831111871192144923545005547197439581380745841010905924928641584334099431149322651892579288971684199066054480307580
    128 128 (by decide +kernel) ?_
  refine attach 108669318444957090238706989287529815622405113390033348514692853949911014854698407604478085550054531844229206921112766091230839910126686703206501014081044993947693865539741595382388280757996359085698279417359514804556828685829945108141010560229668673100903812228956831111871192144923545005547197439581380745841010905924928641584334099431149322651892579288971684199066054480307580
    5879539903217955185485549545590466032149169097844809889584812864676984704959076831827850726207683913496550038543454044114158009024236464458572897481249012436128032199213428856926118215710047393741842997985084680034310774814807902391383838500065129205307479343119022297315452098520956991659644646324199097515213414543447409457053083976927171478271386808604964896764693085848890084388008729412295651955449554745925488222989359785
    128 0 (by decide +kernel) ?_
  simp

-- The private iterate_add_law from the sibling H1 concerns the same map.
-- Here we induct on the other index, using tail_succ.
lemma add_index (k t n : ℕ) : iterate (k+t) n = iterate k (iterate t n) := by
  induction k with
  | zero => simp [iterate]
  | succ k ih => rw [Nat.succ_add, tail_succ, ih, tail_succ k (iterate t n)]

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a030547_R1_H2_R1.H2 := by
  intro single pair
  -- Column zero is the units position. incoming n i is the carry from
  -- the portion strictly below column i, so it is defined even at the end.
  let width (n : ℕ) := (Nat.digits 10 n).length

  let col (n i : ℕ) := n / 10^i % 10

  let incoming (n i : ℕ) : ℕ :=
    if 10^i ≤ n % 10^i + reverseDigits n % 10^i then 1 else 0

  have incoming_le (n i : ℕ) : incoming n i ≤ 1 := by unfold incoming; split <;> omega

  have at_zero (n : ℕ) : incoming n 0 = 0 := by simp [incoming, Nat.mod_one]

  have col_lt (n i : ℕ) : col n i < 10 := Nat.mod_lt _ (by decide)

  have long_div (n i : ℕ) :
      reverseThenAdd n / 10^i = n / 10^i + reverseDigits n / 10^i + incoming n i :=
    Nat.add_div (by positivity)

  have column (n i : ℕ) :
      col (reverseThenAdd n) i + 10 * incoming n (i+1) =
      col n i + col (reverseDigits n) i + incoming n i := by
    have split_col (m : ℕ) : col m i + 10 * (m / 10^(i+1)) = m / 10^i := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact Nat.mod_add_div _ _
    have h := split_col (reverseThenAdd n)
    rw [long_div, long_div] at h
    have := split_col n
    have := split_col (reverseDigits n)
    omega

  -- Work with the reversed list at its original width. Dropping leading
  -- zeros in its numerical value must not shift the reflected indices.
  have col_list (l : List ℕ) (hd : ∀ x ∈ l, x < 10) (i : ℕ) (hi : i < l.length) :
      col (Nat.ofDigits 10 l) i = l[i] := by
    induction l generalizing i with
    | nil => simp at hi
    | cons d ds ih =>
      have h : d < 10 := hd d (by simp)
      rw [Nat.ofDigits_cons]
      cases i with
      | zero => simp [col, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
      | succ i =>
        have he : (d + 10 * Nat.ofDigits 10 ds) / 10 = Nat.ofDigits 10 ds := by omega
        unfold col
        rw [pow_succ', ← Nat.div_div_eq_div_mul, he]
        exact ih (fun x hx => hd x (by simp [hx])) i (by simpa using hi)

  have col_nat (n i : ℕ) (hi : i < width n) : col n i = (Nat.digits 10 n)[i] := by
    have e := col_list (Nat.digits 10 n) (fun _ hx => Nat.digits_lt_base (by decide) hx) i hi
    rwa [Nat.ofDigits_digits] at e

  have rev_col (n i : ℕ) (hi : i < width n) :
      col (reverseDigits n) i = col n (width n - 1 - i) := by
    unfold reverseDigits
    rw [col_list, List.getElem_reverse, col_nat n (width n - 1 - i) (by omega)]
    · intro x hx
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
    · simpa [width] using hi

  have pal_col (n : ℕ) (h : isDecimalPalindrome n) (i : ℕ) (hi : i < width n) :
      col n i = col n (width n - 1 - i) := by
    have e : reverseDigits n = n := by
      unfold reverseDigits
      rw [← show Nat.digits 10 n = _ from h, Nat.ofDigits_digits]
    simpa only [e] using rev_col n i hi


  have rev_lt (n : ℕ) : reverseDigits n < 10 ^ width n := by
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide)
      (l := (Nat.digits 10 n).reverse) (fun x hx => Nat.digits_lt_base (by decide)
      (List.mem_reverse.mp hx))
    rw [List.length_reverse] at h
    exact h

  have div_width (n : ℕ) :
      reverseThenAdd n / 10^width n = incoming n (width n) := by
    rw [long_div, Nat.div_eq_of_lt (show n < 10^width n from Nat.lt_base_pow_length_digits (by decide)),
      Nat.div_eq_of_lt (rev_lt n), zero_add, zero_add]

  have top_col (n : ℕ) :
      col (reverseThenAdd n) (width n) = incoming n (width n) := by
    unfold col
    rw [div_width, Nat.mod_eq_of_lt (by have := incoming_le n (width n); omega)]

  have width_out (n : ℕ) (hn : 0 < n) :
      width (reverseThenAdd n) = width n + incoming n (width n) := by
    have hnn : n ≤ reverseThenAdd n := Nat.le_add_right _ _
    have hpos : reverseThenAdd n ≠ 0 := by omega
    have lt1 : n < 10 ^ width n := Nat.lt_base_pow_length_digits (by decide)
    have lt2 : reverseThenAdd n < 10 ^ width (reverseThenAdd n) :=
      Nat.lt_base_pow_length_digits (by decide)
    have h1 : 10 ^ width n ≤ 10 * n := Nat.base_pow_length_digits_le 10 n (by decide) (by omega)
    have h2 : 10 ^ width (reverseThenAdd n) ≤ 10 * reverseThenAdd n :=
      Nat.base_pow_length_digits_le 10 _ (by decide) hpos
    have h : width n ≤ width (reverseThenAdd n) := by
      by_contra! hl
      have ht : 10 ^ (width (reverseThenAdd n)+1) ≤ 10 ^ width n :=
        Nat.pow_le_pow_right (by decide) hl
      rw [pow_succ] at ht
      omega
    have hm : width (reverseThenAdd n) ≤ width n + 1 := by
      by_contra! hl
      have ht : 10 ^ (width n+1+1) ≤ 10 ^ width (reverseThenAdd n) :=
        Nat.pow_le_pow_right (by decide) hl
      have hs : reverseThenAdd n < 2 * 10 ^ width n := by
        unfold reverseThenAdd
        have := rev_lt n
        omega
      rw [pow_succ, pow_succ] at ht
      omega
    have d := div_width n
    by_cases he : width (reverseThenAdd n) = width n
    · rw [he] at lt2
      rw [Nat.div_eq_of_lt lt2] at d
      omega
    · have he' : width (reverseThenAdd n) = width n + 1 := by omega
      rw [he', pow_succ] at h2
      have := Nat.div_pos (show 10^width n ≤ reverseThenAdd n by omega) (by positivity)
      have := incoming_le n (width n)
      omega

  have mirror_column (n i : ℕ) (hi : i < width n) :
      col (reverseThenAdd n) (width n - 1 - i) + 10 * incoming n (width n - i) =
      col n i + col (reverseDigits n) i + incoming n (width n - 1 - i) := by
    have h := column n (width n - 1 - i)
    rw [rev_col _ _ (by omega), show width n - 1 - (width n - 1 - i) = i by omega,
      show width n - 1 - i + 1 = width n - i by omega] at h
    rw [rev_col _ _ hi]
    omega


  -- At fixed width, start with the two zero boundary carries. Equality
  -- of mirrored output digits forces the next two carries to vanish.
  have no_carry (n : ℕ) (hp : isDecimalPalindrome (reverseThenAdd n))
      (hw : width (reverseThenAdd n) = width n) (hl : incoming n (width n) = 0)
      (i : ℕ) (hi : i ≤ width n) :
      incoming n i = 0 ∧ incoming n (width n - i) = 0 := by
    induction i with
    | zero => exact ⟨at_zero n, by simpa⟩
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      have h3 := column n i
      have h4 := mirror_column n i (by omega)
      have he := pal_col _ hp i (by omega)
      rw [hw] at he
      rw [show width n - (i+1) = width n - 1 - i by omega]
      omega

  -- With a final carry, the reflected index shifts by one. An output
  -- digit is then a sum of two carries, hence at most two. Compare the
  -- two palindrome cases in Ando, Carry Asymmetry, Palindrome
  -- Characterization, and Conditional Non-Convergence in the
  -- Reverse-and-Add Process (2026). We only need these implications.
  have overflow_step (n : ℕ) (hp : isDecimalPalindrome (reverseThenAdd n))
      (hw : width (reverseThenAdd n) = width n + 1)
      (i : ℕ) (hi : i ≤ width n) :
      col (reverseThenAdd n) (width n - i) = incoming n i + incoming n (width n - i) := by
    induction i with
    | zero => simp [top_col, at_zero]
    | succ i ih =>
      have ih' := ih (by omega)
      have he := pal_col _ hp i (by omega)
      rw [hw, Nat.add_sub_cancel] at he
      have h1 := column n i
      have h2 := mirror_column n i (by omega)
      have := col_lt (reverseThenAdd n) (width n - 1 - i)
      have := incoming_le n (width n - i)
      have := incoming_le n (width n - 1 - i)
      have := incoming_le n (i+1)
      rw [show width n - (i+1) = width n - 1 - i by omega]
      omega


  -- A digit below nine is at most one greater than its partner at the
  -- old width. This turns an ordinary local pattern in an output into
  -- a large opposite sum for the next addition.
  have near_reflect (m i : ℕ) (hi : i < width m)
      (hn : col (reverseThenAdd m) i ≤ 8) :
      col (reverseThenAdd m) i ≤ col (reverseThenAdd m) (width m - 1 - i) + 1 := by
    have h1 := column m i
    have h2 := mirror_column m i hi
    have := col_lt (reverseThenAdd m) (width m - 1 - i)
    have := incoming_le m i
    have := incoming_le m (width m - 1 - i)
    omega

  have large_fixed (m : ℕ) (hw : width (reverseThenAdd m) = width m)
      (i : ℕ) (hi : i < width (reverseThenAdd m)) (h6 : 6 ≤ col (reverseThenAdd m) i)
      (h8 : col (reverseThenAdd m) i ≤ 8) :
      10 ≤ col (reverseThenAdd m) i + col (reverseThenAdd m) (width (reverseThenAdd m) - 1 - i) := by
    rw [hw]
    have := near_reflect m i (by omega) h8
    omega

  have large_grown (m : ℕ) (hw : width (reverseThenAdd m) = width m + 1)
      (i : ℕ) (hi : i+1 < width (reverseThenAdd m)) (h8 : col (reverseThenAdd m) i ≤ 8)
      (hbig : 11 ≤ col (reverseThenAdd m) i + col (reverseThenAdd m) (i+1)) :
      10 ≤ col (reverseThenAdd m) (i+1) +
        col (reverseThenAdd m) (width (reverseThenAdd m) - 1 - (i+1)) := by
    have := near_reflect m i (by omega) h8
    rw [show width (reverseThenAdd m) - 1 - (i+1) = width m - 1 - i by omega]
    omega

  have fixed_obstruction (n : ℕ) (hp : isDecimalPalindrome (reverseThenAdd n))
      (hw : width (reverseThenAdd n) = width n) (hl : incoming n (width n) = 0)
      (i : ℕ) (hi : i < width n) :
      col n i + col n (width n - 1 - i) < 10 := by
    have h := column n i
    rw [rev_col _ _ hi, (no_carry n hp hw hl i hi.le).1,
      (no_carry n hp hw hl (i+1) hi).1] at h
    have := col_lt (reverseThenAdd n) i
    omega

  have growth_obstruction (n : ℕ) (hp : isDecimalPalindrome (reverseThenAdd n))
      (hw : width (reverseThenAdd n) = width n + 1)
      (i : ℕ) (hi : i < width (reverseThenAdd n)) : col (reverseThenAdd n) i ≤ 2 := by
    have he := pal_col _ hp i hi
    rw [hw, Nat.add_sub_cancel, overflow_step n hp hw _ (by omega)] at he
    have := incoming_le n i
    have := incoming_le n (width n - i)
    omega


  have short_col (n i : ℕ) (hc : 0 < col n i) : i < width n := by
    by_contra! h
    have h1 : n < 10^width n := Nat.lt_base_pow_length_digits (by decide)
    have h2 : 10^width n ≤ 10^i := Nat.pow_le_pow_right (by decide) h
    unfold col at hc
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2)] at hc
    simp at hc

  have width_pos (n : ℕ) (hn : 0 < n) : 0 < width n := by
    have h : n < 10^width n := Nat.lt_base_pow_length_digits (by decide)
    by_contra! h0
    rw [show width n = 0 by omega] at h
    simp at h
    omega

  have top_bounds (n : ℕ) (hn : 0 < n) :
      0 < n / 10^(width n - 1) ∧ n / 10^(width n - 1) < 10 := by
    have he : 10^width n = 10^(width n - 1) * 10 := by
      rw [← pow_succ, Nat.sub_add_cancel (width_pos n hn)]
    have h : n < 10^width n := Nat.lt_base_pow_length_digits (by decide)
    have h' : 10^width n ≤ 10 * n := Nat.base_pow_length_digits_le 10 _ (by decide) (by omega)
    rw [he] at h h'
    exact ⟨Nat.div_pos (by omega) (by positivity), (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (by omega)⟩

  have top_eq (n : ℕ) (hn : 0 < n) : col n (width n - 1) = n / 10^(width n - 1) :=
    Nat.mod_eq_of_lt (top_bounds n hn).2

  have lead_grown (m : ℕ) (hm : 0 < m) (hw : width (reverseThenAdd m) = width m + 1) :
      reverseThenAdd m / 10^(width (reverseThenAdd m) - 1) = 1 := by
    have hw' := width_out m hm
    rw [hw, Nat.add_sub_cancel, div_width]
    omega

  have lead_fixed (m : ℕ) (hm : 0 < m) (hw : width (reverseThenAdd m) = width m) :
      col (reverseThenAdd m) (width (reverseThenAdd m) - 1) ≤ col (reverseThenAdd m) 0 + 1 := by
    have he := width_out m hm
    have h1 := column m 0
    have h2 := mirror_column m 0 (width_pos m hm)
    have := incoming_le m (width m - 1)
    have := col_lt (reverseThenAdd m) (width m - 1)
    have := at_zero m
    simp only [Nat.sub_zero] at h2
    rw [hw]
    omega

  have pos_step {n : ℕ} (hn : 0 < n) : 0 < reverseThenAdd n := Nat.add_pos_left hn _

  have orbit_pos (i : ℕ) {n : ℕ} (hn : 0 < n) : 0 < iterate i n := by
    induction i with
    | zero => exact hn
    | succ i ih => rw [tail_succ]; exact pos_step ih

  -- For a previous width increase the new leading digit is one.
  -- Otherwise the leading digit is at most the units digit plus one.
  -- A leading digit at least six therefore settles the outer pair.
  have marker (m : ℕ) (hm : 0 < m) (n : ℕ) (he : n = reverseThenAdd m)
      (single : ∀ p : ℕ, 2 ≤ n / 10^p → n / 10^p ≤ 5 → n / 10^p + n % 10 < 10 →
        ∃ i : ℕ, 6 ≤ col n i ∧ col n i ≤ 8)
      (pair : ∀ p : ℕ, n / 10^p = 1 → n % 10 < 9 →
        ∃ i : ℕ, 6 ≤ col n i ∧ col n i ≤ 8 ∧ 11 ≤ col n i + col n (i+1)) :
      ∃ i < width n, 10 ≤ col n i + col n (width n - 1 - i) := by
    have hn : 0 < n := he.symm ▸ pos_step hm
    have h0 : col n 0 = n % 10 := by simp [col]
    have ht := top_eq n hn
    have hl := (top_bounds n hn).1
    by_cases hout : 10 ≤ n / 10^(width n - 1) + n % 10
    · exact ⟨0, width_pos n hn, by rw [Nat.sub_zero, ht, h0, Nat.add_comm]; exact hout⟩
    have hw := width_out m hm
    rw [← he] at hw
    have hc := incoming_le m (width m)
    by_cases hg : width n = width m + 1
    · have h1 : n / 10^(width n - 1) = 1 := by
        subst n
        exact lead_grown m hm hg
      obtain ⟨i,h6,h8,hs⟩ := pair _ h1 (by omega)
      have hi : i+1 < width n := short_col _ _ (by omega)
      subst n
      exact ⟨i+1,hi,large_grown m hg i hi h8 hs⟩
    · have hf : width n = width m := by omega
      have hb : col n (width n - 1) ≤ col n 0 + 1 := by
        subst n
        exact lead_fixed m hm hf
      have hh : ∃ i, 6 ≤ col n i ∧ col n i ≤ 8 := by
        by_cases h1 : n / 10^(width n - 1) = 1
        · obtain ⟨i,h6,h8,_⟩ := pair _ h1 (by omega)
          exact ⟨i,h6,h8⟩
        · exact single (width n - 1) (by omega) (by omega) (by omega)
      obtain ⟨i,h6,h8⟩ := hh
      have hi : i < width n := short_col _ _ (by omega)
      subst n
      exact ⟨i,hi,large_fixed m hf i hi h6 h8⟩
  -- The first unchecked output is term 1039. We need a large sum in
  -- its input for the fixed-width case and in itself for the growth case.
  have marked (k : ℕ) (hk : 1038 ≤ k) :
      ∃ i < width (iterate k 196),
        10 ≤ col (iterate k 196) i + col (iterate k 196) (width (iterate k 196) - 1 - i) := by
    apply marker (iterate (k-1) 196) (orbit_pos _ (by decide)) _ _ (single k hk) (pair k hk)
    rw [← tail_succ, Nat.sub_add_cancel (by omega)]
  intro j
  by_cases hj : j < 1024
  · exact first_terms _ hj
  rw [← add_index, show j+15 = (j+14)+1 by omega, tail_succ]
  let n := iterate (j+14) 196
  change ¬ isDecimalPalindrome (reverseThenAdd n)
  intro hp
  have hn : 0 < n := orbit_pos _ (by decide)
  have hw := width_out n hn
  have hc := incoming_le n (width n)
  by_cases hz : incoming n (width n) = 0
  · obtain ⟨i, hi, hb⟩ := marked (j+14) (by omega)
    exact (Nat.not_le.mpr (fixed_obstruction n hp (by omega) hz i hi)) hb
  · have hb : ∃ i < width (reverseThenAdd n), 10 ≤ col (reverseThenAdd n) i +
        col (reverseThenAdd n) (width (reverseThenAdd n) - 1 - i) := by
      have h := marked (j+14+1) (by omega)
      rw [tail_succ] at h
      exact h
    obtain ⟨i, hi, h⟩ := hb
    have small := growth_obstruction n hp (by omega)
    have := small i hi
    have := small (width (reverseThenAdd n) - 1 - i) (by omega)
    omega

end OMA.R_oeis_a030547_R1_H2_R1_H2_R1
