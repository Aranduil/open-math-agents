import OMAStatements.S_oeis_a087599

-- Credit: @sunidhiashtekar
namespace OMA.R_oeis_a087599_R1
open OMA.S_oeis_a087599

private abbrev tri (k : ℕ) : ℕ := k*(k+1)/2

/-- A block seal includes the first digit of the following block. This
accounts for the difference across the boundary, even at padded zeros. -/
theorem split (lo : List ℕ) (b : ℕ) (hi : List ℕ) :
    ddList (lo ++ b :: hi) =
      ddList (lo ++ [b]) + 10^lo.length * ddList (b :: hi) := by
  induction lo with
  | nil => simp [ddList]
  | cons a lo ih =>
    cases lo with
    | nil => simp [ddList]
    | cons c cs =>
      simp only [List.cons_append, ddList, List.length_cons, pow_succ] at ih ⊢
      rw [ih]
      ring

theorem block_lt (lo : List ℕ) (b : ℕ)
    (hl : ∀ d ∈ lo, d < 10) (hb : b < 10) :
    ddList (lo ++ [b]) < 10^lo.length := by
  induction lo with
  | nil => simp [ddList]
  | cons a lo ih =>
    have ha := hl a (by simp)
    have ht : ∀ d ∈ lo, d < 10 := fun d hd => hl d (by simp [hd])
    specialize ih ht
    cases lo with
    | nil =>
      simp [ddList, absDiff]
      split <;> omega
    | cons c cs =>
      have hc := ht c (by simp)
      have hdiff : absDiff a c < 10 := by unfold absDiff; split <;> omega
      simp only [List.cons_append, ddList, List.length_cons, pow_succ] at ih ⊢
      omega

theorem digit_prefix (lo : List ℕ) (b : ℕ) (hi : List ℕ)
    (hl : ∀ d ∈ lo, d < 10) (hb : b < 10) :
    ddList (lo ++ b :: hi) / 10^lo.length = ddList (b :: hi) ∧
    ddList (lo ++ b :: hi) % 10^lo.length = ddList (lo ++ [b]) := by
  rw [split]
  have hpos : 0 < 10^lo.length := by positivity
  have hlt := block_lt lo b hl hb
  simp [Nat.add_mul_div_left, hpos, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

theorem tri_period (k M q : ℕ) :
    tri (k + 2*M*q) % M = tri k % M := by
  have h : (k+2*M*q)*(k+2*M*q+1) = k*(k+1)+2*(M*(q*(2*k+2*M*q+1))) := by ring
  simp [tri, h, Nat.add_mul_div_left]

/-- The exact arithmetic test used on every output. -/
theorem square_test (m : ℕ) : IsTriangular m ↔ IsSquare (8*m+1) := by
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨2*k+1,?_⟩
    have he : 2 ∣ k*(k+1) := by
      rcases Nat.even_or_odd k with ⟨t,ht⟩ | ⟨t,ht⟩
      · exact dvd_mul_of_dvd_left ⟨t,by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨t+1,by omega⟩ _
    have hh := Nat.div_mul_cancel he
    nlinarith
  · rintro ⟨r,hr⟩
    have hmod := congrArg (· % 2) hr
    simp [Nat.mul_mod] at hmod
    refine ⟨r/2,?_⟩
    have hodd : r%2=1 := by
      have hx := Nat.mod_lt r (by decide : 0<2)
      by_contra he
      have h0 : r%2=0 := by omega
      simp [h0] at hmod
      omega
    have hh : r=2*(r/2)+1 := by omega
    have heq : (r/2)*(r/2+1)=2*m := by nlinarith [congrArg (fun x : ℕ => x*x) hh]
    omega

theorem nonzero_with_indices {n m k j : ℕ} (hm : m ≠ 0)
    (hd : (Nat.digits 10 m).length = n) (hk : tri k = m) (hj : tri j = digitDiff m) :
    a n ≠ 0 := by
  have hx : m ∈ {x : ℕ | x ≠ 0 ∧ (Nat.digits 10 x).length = n ∧ InA087597 x} :=
    ⟨hm,hd,⟨k,hk⟩,j,hj⟩
  exact (Nat.sInf_mem ⟨m,hx⟩).1


/-- Intervals of width 8 M² W, up to prefix W, contain triangular
multiples of M. The index can additionally be taken divisible by 2 M. -/
theorem grid_interval {M W h : ℕ} (hm : 0 < M) (hw : 0 < W) (hh : h ≤ W) :
    ∃ k : ℕ, h*(8*M^2*W) ≤ tri (2*M*k) ∧
      tri (2*M*k) < (h+1)*(8*M^2*W) ∧ M ∣ tri (2*M*k) := by
  let B := 8*M^2*W
  let F := fun k : ℕ => M*k*(2*M*k+1)
  have evalF (k : ℕ) : tri (2*M*k) = F k := by
    unfold tri F
    rw [show 2*M*k*(2*M*k+1)=2*(M*k*(2*M*k+1)) by ring]
    simp
  have hB : 0 < B := by dsimp [B]; positivity
  have hlast : h*B ≤ F (2*W) := by
    calc h*B ≤ W*B := Nat.mul_le_mul_right _ hh
         _ ≤ F (2*W) := by dsimp [F,B]; nlinarith
  have ex : ∃ k, h*B ≤ F k := ⟨_,hlast⟩
  let k := Nat.find ex
  have hlo : h*B ≤ F k := Nat.find_spec ex
  have hk : k ≤ 2*W := Nat.find_min' ex hlast
  refine ⟨k,by simpa [evalF] using hlo,?_,?_⟩
  · rw [evalF, Nat.add_mul, one_mul]
    change F k < h*B+B
    cases he : k with
    | zero => simp [F]; omega
    | succ j =>
      have hprev : F j < h*B := Nat.lt_of_not_ge (Nat.find_min ex (show j < k by omega))
      have hstep : F (j+1) ≤ F j + 4*M^2*(j+1) := by
        dsimp [F]
        have ht := Nat.mul_le_mul_left M (show 1 ≤ 2*M by omega)
        nlinarith
      have hcap : 4*M^2*(j+1) ≤ B := by
        calc _ ≤ 4*M^2*(2*W) := Nat.mul_le_mul_left _ (by omega)
             _ = B := by dsimp [B]; ring
      omega
  · rw [evalF]
    exact ⟨k*(2*M*k+1),by dsimp [F]; ring⟩

theorem decimal_prefix (h low d : ℕ) (hh : 0<h) (hl : low<10^d) :
    digitDiff (low+10^d*h) / 10^d = digitDiff h := by
  let lo := Nat.digitsAppend 10 d low
  have hlen : lo.length=d := Nat.length_digitsAppend (by decide) _ hl
  have hds : Nat.digits 10 (low+10^d*h) = lo ++ Nat.digits 10 h := by
    have hs := @Nat.digits_append_zeroes_append_digits 10 (d-(Nat.digits 10 low).length) h low (by decide) hh
    have hle := (Nat.digits_length_le_iff (by decide : 1 < 10) low).mpr hl
    simpa [lo,Nat.digitsAppend,show (Nat.digits 10 low).length+(d-(Nat.digits 10 low).length)=d by omega] using hs.symm
  obtain ⟨b,bs,hbs⟩ := List.exists_cons_of_ne_nil (Nat.digits_ne_nil_iff_ne_zero.mpr hh.ne' : Nat.digits 10 h ≠ [])
  have hb : b<10 := Nat.digits_lt_base (by decide : 1<10) (by rw [hbs]; simp : b ∈ Nat.digits 10 h)
  unfold digitDiff
  rw [hds,hbs,← hlen]
  exact (digit_prefix lo b bs (fun _ hx => Nat.lt_of_mem_digitsAppend (by decide : 1<10) _ _ hx) hb).1

/-- Appending s+1 zeros makes the last s adjacent differences zero. -/
theorem zero_suffix (s v : ℕ) (hv : 0<v) : 10^s ∣ digitDiff (10^(s+1)*v) := by
  have aux (z : List ℕ) : ∀ t : ℕ, ddList (List.replicate (t+1) 0 ++ z) = 10^t * ddList (0::z) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.replicate_succ, List.cons_append]
      rw [List.replicate_succ, List.cons_append] at ih ⊢
      simp only [ddList, absDiff, le_refl, ↓reduceIte, Nat.sub_self,Nat.zero_add] at ih ⊢
      rw [ih, pow_succ]
      ring
  rw [digitDiff, Nat.digits_base_pow_mul (by decide) hv, aux]
  exact dvd_mul_right _ _


/-- Holding any positive input prefix fixed, sufficiently many free digits
produce a false match of triangular numbers in the high block and the low
s positions. The second triangular number is strictly different from the
actual digit difference. The two half-blocks guarantee this last point. -/
theorem false_match (h s r : ℕ) (hh : 0<h)
    (hr : 2*max h (digitDiff h)+1 ≤ 625*10^r) :
    let d := 2*(s+1)+r+4
    ∃ k j : ℕ, tri k / 10^d = h ∧
      digitDiff (tri k) / 10^d = tri j / 10^d ∧
      digitDiff (tri k) % 10^s = tri j % 10^s ∧
      digitDiff (tri k) ≠ tri j := by
  dsimp only
  let d := 2*(s+1)+r+4
  let M := 10^(s+1)
  let W := 625*10^r
  let B := 8*M^2*W
  let v := digitDiff h
  have hm : 0<M := by dsimp [M]; positivity
  have hw : 0<W := by dsimp [W]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hP : 10^d=2*B := by
    dsimp [d,B,M,W]
    rw [show 2*(s+1)=(s+1)*2 by omega, pow_add, pow_add, pow_mul]
    ring
  have hh2 : 2*h ≤ W := by dsimp [W]; omega
  have hv2 : 2*v+1 ≤ W := by dsimp [W,v]; omega
  obtain ⟨x,lx,ux,dx⟩ := grid_interval hm hw hh2
  obtain ⟨y,ly,uy,dy⟩ := grid_interval hm hw (show 2*v ≤ W by omega)
  obtain ⟨z,lz,uz,dz⟩ := grid_interval hm hw hv2
  change 2*h*B ≤ _ at lx
  change _ < (2*h+1)*B at ux
  change 2*v*B ≤ _ at ly
  change _ < (2*v+1)*B at uy
  change (2*v+1)*B ≤ _ at lz
  change _ < (2*v+1+1)*B at uz
  have block {p t : ℕ} (hl : 2*p*B ≤ t) (hu : t < (2*p+2)*B) :
      t / 10^d=p := by
    apply Nat.div_eq_of_lt_le
    · rw [hP]; nlinarith
    · rw [hP]; nlinarith
  have qx : tri (2*M*x) / 10^d = h := block lx (by nlinarith)
  have qy : tri (2*M*y) / 10^d = v := block ly (by nlinarith)
  have qz : tri (2*M*z) / 10^d = v := block (by nlinarith) (by nlinarith)
  have xpre : digitDiff (tri (2*M*x)) / 10^d = v := by
    have eq := Nat.mod_add_div (tri (2*M*x)) (10^d)
    rw [qx] at eq
    nth_rewrite 1 [←eq]
    exact decimal_prefix h _ d hh (Nat.mod_lt _ (by positivity))
  have xd : 10^s ∣ digitDiff (tri (2*M*x)) := by
    obtain ⟨t,ht⟩ := dx
    have htpos : 0<t := by
      by_contra! hn
      have : t=0 := by omega
      rw [this, Nat.mul_zero] at ht
      have hp : 0<2*h*B := by positivity
      omega
    rw [ht]
    exact zero_suffix s t htpos
  have divides : 10^s ∣ M := ⟨10,by simp [M,pow_succ]⟩
  by_cases he : digitDiff (tri (2*M*x)) = tri (2*M*y)
  · exact ⟨2*M*x,2*M*z,qx,xpre.trans qz.symm,
      (Nat.mod_eq_zero_of_dvd xd).trans (Nat.mod_eq_zero_of_dvd (divides.trans dz)).symm,by omega⟩
  · exact ⟨2*M*x,2*M*y,qx,xpre.trans qy.symm,
      (Nat.mod_eq_zero_of_dvd xd).trans (Nat.mod_eq_zero_of_dvd (divides.trans dy)).symm,he⟩
/-- Witness indices for lengths 1 through 23 use the OEIS A087599 b-file
generated by Sean A. Irvine on 2026-12-02. Further entries, if present,
come from the exact prefix and suffix search in search.cpp. -/
private def indices : List (ℕ × ℕ) := [
  (1, 0),
  (4, 1),
  (14, 5),
  (66, 4),
  (183, 102),
  (458, 175),
  (2107, 73),
  (5351, 2501),
  (21028, 1543),
  (46627, 19066),
  (151014, 26169),
  (668696, 49401),
  (1590424, 533579),
  (10086597, 3412697),
  (14922197, 636257),
  (69279085, 17901080),
  (149273100, 8137289),
  (505876343, 174585877),
  (1462958671, 595167933),
  (4714797473, 80151966),
  (15066149576, 2076059933),
  (66935936095, 6961207863),
  (153373459223, 35090685453),
  (1289788782087, 324346124011),
  (2980531372514, 85033312959)]

set_option maxRecDepth 4096 in
private theorem checked : ∀ t : Fin 25,
    let w := indices.getD t.val (0,0)
    let m := tri w.1
    m ≠ 0 ∧ (Nat.digits 10 m).length=t.val+1 ∧ tri w.2=digitDiff m := by decide

theorem through_25 (n : ℕ) (hn : 1≤n) (hb : n≤25) : a n ≠ 0 := by
  obtain ⟨t,rfl⟩ : ∃ t, n=t+1 := ⟨n-1,by omega⟩
  have h := checked ⟨t,by omega⟩
  exact nonzero_with_indices h.1 h.2.1 rfl h.2.2

/-- Largest triangular index with value at most m. -/
private abbrev lastIndex (m : ℕ) : ℕ := (Nat.sqrt (8*m+1)-1)/2

theorem index_le_iff (k m : ℕ) : k ≤ lastIndex m ↔ tri k ≤ m := by
  have twice : 2 * tri k = k*(k+1) := by
    have he : 2 ∣ k*(k+1) := by
      rcases Nat.even_or_odd k with ⟨u,hu⟩ | ⟨u,hu⟩
      · exact dvd_mul_of_dvd_left ⟨u,by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨u+1,by omega⟩ _
    exact (Nat.mul_comm ..).trans (Nat.div_mul_cancel he)
  have hs : 1 ≤ Nat.sqrt (8*m+1) := Nat.le_sqrt.mpr (by omega)
  unfold lastIndex
  have eq : (2*k+1)^2 = 8*tri k+1 := by nlinarith
  constructor
  · intro hi
    have hu : 2*k+1 ≤ Nat.sqrt (8*m+1) := by omega
    have := Nat.le_sqrt'.mp hu
    omega
  · intro ht
    have hu : 2*k+1 ≤ Nat.sqrt (8*m+1) := Nat.le_sqrt'.mpr (by omega)
    omega

/-- All candidates in an open interval can be checked by integral square
roots, across precisely the triangular indices in that interval. -/
theorem interval_test (x y : ℕ) (hy : 0 < y) :
    (∃ z : ℕ, x < z ∧ z < y ∧ InA087597 z) ↔
    ∃ k ∈ Finset.Ioc (lastIndex x) (lastIndex (y-1)),
      let v := 8*digitDiff (tri k)+1
      Nat.sqrt v * Nat.sqrt v = v := by
  have test (k : ℕ) :
      IsTriangular (digitDiff (tri k)) ↔
        let v := 8*digitDiff (tri k)+1
        Nat.sqrt v * Nat.sqrt v = v := by
    rw [square_test]
    exact (show IsSquare _ ↔ ∃ w : ℕ, w*w = _ from
      ⟨fun ⟨w,hw⟩ => ⟨w,hw.symm⟩,fun ⟨w,hw⟩ => ⟨w,hw.symm⟩⟩).trans (Nat.exists_mul_self _)
  constructor
  · rintro ⟨z,hxz,hzy,⟨k,rfl⟩,hd⟩
    change tri k < y at hzy
    change x < tri k at hxz
    refine ⟨k,Finset.mem_Ioc.mpr ⟨?_,(index_le_iff ..).mpr (by omega)⟩,(test k).mp hd⟩
    exact lt_of_not_ge (fun h => (not_le_of_gt hxz) ((index_le_iff ..).mp h))
  · rintro ⟨k,hk,hv⟩
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hk
    have hb := (index_le_iff ..).mp hr
    exact ⟨tri k,lt_of_not_ge (fun h => (not_le_of_gt hl) ((index_le_iff ..).mpr h)),
      by omega,⟨k,rfl⟩,(test k).mpr hv⟩

/-- One empty finite index interval is exactly a counterexample at length n. -/
theorem zero_iff_empty_scan (n : ℕ) (hn : 0 < n) :
    a n = 0 ↔ ¬ ∃ k ∈ Finset.Ioc (lastIndex (10^(n-1)-1)) (lastIndex (10^n-1)),
      let v := 8*digitDiff (tri k)+1
      Nat.sqrt v * Nat.sqrt v = v := by
  rw [← interval_test _ _ (by positivity : 0 < 10^n)]
  have hp : 0 < 10^(n-1) := by positivity
  have length_ok (z : ℕ) : (10^(n-1)-1 < z ∧ z < 10^n) ↔
      (Nat.digits 10 z).length = n := by
    have hlo := Nat.lt_digits_length_iff (k := n-1) (by decide : 1 < 10) z
    have hhi := Nat.digits_length_le_iff (k := n) (by decide : 1 < 10) z
    omega
  constructor
  · rintro hzero ⟨z,hl,hu,⟨i,hi⟩,j,hj⟩
    exact nonzero_with_indices (by omega) ((length_ok z).mp ⟨hl,hu⟩) hi hj hzero
  · intro missing
    have hempty : {m : ℕ | m ≠ 0 ∧ (Nat.digits 10 m).length = n ∧ InA087597 m} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨_,hz,hg⟩
      obtain ⟨hl,hu⟩ := (length_ok z).mpr hz
      exact missing ⟨z,hl,hu,hg⟩
    simp [a,hempty]

/-- A term of length 25 beyond the published 23-term minimum table. -/
theorem witness_25 : tri 2980531372514 = 4441783631271584583026355 ∧
    digitDiff 4441783631271584583026355 = tri 85033312959 ∧
    a 25 ≠ 0 := by
  refine ⟨by decide,by decide,?_⟩
  exact nonzero_with_indices (m := 4441783631271584583026355) (k := 2980531372514)
    (j := 85033312959) (by decide) (by decide) (by decide) (by decide)


/-- The independent infinitude question recorded as OEIS A087597, stated
using the digit transform of the present upstream declaration. -/
def H1 : Prop := ∀ bound : ℕ, ∃ x, bound < x ∧ InA087597 x

/-- Only gaps beyond the verified initial range need interpolation. The
new term can have any length and need only lie strictly between the
endpoints. Checking a proposed pair of endpoints is a finite problem. -/
def H2 : Prop := ∀ x y : ℕ, 10^(25-1) ≤ x → InA087597 x → InA087597 y →
    (Nat.digits 10 x).length+1 < (Nat.digits 10 y).length →
    ∃ k ∈ Finset.Ioc (lastIndex x) (lastIndex (y-1)),
      let v := 8*digitDiff (tri k)+1
      Nat.sqrt v * Nat.sqrt v = v

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087599.main := by
  classical
  intro unbounded fill n hn
  by_cases small : n ≤ 25
  · exact through_25 n hn small
  let threshold := 10^(n-1)
  let P := fun m : ℕ => m<threshold ∧ InA087597 m
  let x := Nat.findGreatest P threshold
  let Q := fun m : ℕ => threshold ≤ m ∧ InA087597 m
  obtain ⟨big,hbig,hgood⟩ := unbounded threshold
  have above : ∃ m, Q m := ⟨big,hbig.le,hgood⟩
  let y := Nat.find above
  have hy : Q y := Nat.find_spec above
  have anchor := checked ⟨25-1,by decide⟩
  let w := indices.getD (25-1) (0,0)
  have lenw : (Nat.digits 10 (tri w.1)).length=25 := anchor.2.1
  have hw : InA087597 (tri w.1) := ⟨⟨w.1,rfl⟩,w.2,anchor.2.2⟩
  have low : tri w.1 < threshold := (Nat.digits_length_le_iff (by decide : 1<10) _).mp (by omega)
  have hwp : P (tri w.1) := ⟨low,hw⟩
  have hx : P x := Nat.findGreatest_spec low.le hwp
  have hwx : tri w.1 ≤ x := by
    by_contra! bad
    exact Nat.findGreatest_is_greatest bad low.le hwp
  have base : 10^(25-1) ≤ x := by
    apply le_trans _ hwx
    apply (Nat.lt_digits_length_iff (by decide : 1<10) _).mp
    omega
  have err : (Nat.digits 10 x).length ≤ n-1 :=
    (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hx.1
  have up : n-1 < (Nat.digits 10 y).length :=
    (Nat.lt_digits_length_iff (by decide : 1<10) _).mpr hy.1
  have hit : (Nat.digits 10 y).length=n := by
    by_contra! wrong
    have pos : 0 < threshold := by dsimp [threshold]; positivity
    obtain ⟨z,hxz,hzy,hz⟩ := (interval_test x y (pos.trans_le hy.1)).mpr
      (fill x y base hx.2 hy.2 (by omega))
    by_cases hzt : z<threshold
    · exact Nat.findGreatest_is_greatest hxz hzt.le ⟨hzt,hz⟩
    · exact Nat.find_min above hzy ⟨by omega,hz⟩
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hy.2
  have hyn : y ≠ 0 := by
    intro hy0
    rw [hy0] at hit
    simp at hit
    omega
  exact nonzero_with_indices hyn hit hi hj

/-- Both residual statements are necessary as well. -/
theorem residuals_of_main (h : type_of% @OMA.S_oeis_a087599.main) : H1 ∧ H2 := by
  classical
  have exists_at (n : ℕ) (hn : 0<n) :
      ∃ m, m≠0 ∧ (Nat.digits 10 m).length=n ∧ InA087597 m := by
    by_contra he
    have hempty : {m : ℕ | m ≠ 0 ∧ (Nat.digits 10 m).length=n ∧ InA087597 m} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      exact fun m hm => he ⟨m,hm⟩
    have hz := h n hn
    simp [a,hempty] at hz
  constructor
  · intro b
    obtain ⟨m,_,hm,hg⟩ := exists_at ((Nat.digits 10 b).length+1) (by omega)
    exact ⟨m,by
      by_contra! le
      have := Nat.le_length_digits_le 10 m b le
      omega,hg⟩
  · intro x y _ _ _ hskip
    have ypos : 0 < y := by
      by_contra! hle
      have hy0 : y = 0 := by omega
      simp [hy0] at hskip
    apply (interval_test x y ypos).mp
    obtain ⟨z,_,hz,hg⟩ := exists_at ((Nat.digits 10 x).length+1) (by omega)
    refine ⟨z,?_,?_,hg⟩
    · by_contra! le
      have := Nat.le_length_digits_le 10 z x le
      omega
    · by_contra! le
      have := Nat.le_length_digits_le 10 y z le
      omega

end OMA.R_oeis_a087599_R1
