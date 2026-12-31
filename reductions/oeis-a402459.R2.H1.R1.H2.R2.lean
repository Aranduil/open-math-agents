import OMAReductions.R_oeis_a402459_R2_H1_R1

-- Reduction oeis-a402459.R2.H1.R1.H2.R2 of step oeis-a402459.R2.H1.R1.H2
-- Credit: @Magicalliuning

/-!
Recover the unknown length and both square values from a single suffix.
Liuning Peng with OpenAI Codex. Original question: Himesh Neupane, OEIS
A402459. Parent R2 by @YizhiJiao, length split by @walterreade.
The executable digit-lifting version is in
https://github.com/Magicalliuning/math-research-supplements/tree/c42ab1351201ae28d2611c21c5456b89783e55b5/increments/a402459/suffix-recovery

For k = 11 times a power of two, one suffix D tests the whole interval
k ≤ L < 2k including both parities. A single modular power extracts
the sign of the shifted root that is 1 modulo 3. The size window fixes
the actual sign. The remaining steps are indexed only by the scale and
the prescribed suffix. Both are open. No primitivity assumption is needed.
-/

namespace OMA.R_oeis_a402459_R2_H1_R1_H2_R2

/-- The zero suffix. Only one test at each scale. -/
def H1 : Prop :=
  ∀ j : ℕ,
    let k := 11 * 2^j
    let P := 3^k
    let D := 0
    let r := ((D + P/2)^((P+1)/2)) % P
    let y := if 3 * min r (P-r) < P then min r (P-r) else max r (P-r)
    let L := Nat.log 3 (2*y^2+1)
    let X := (2*y^2+1-3^L)/2
    k ≤ L → L < 2*k → 2*y^2+1 = 2*X+3^L →
    3^(L-1) ≤ X → 2*X < 3^L → X%P = D → IsSquare X →
    ∃ i < L, X/3^i%3 = 2

/-- A nonzero suffix with no forbidden trit. -/
def H2 : Prop :=
  ∀ j D : ℕ,
    let k := 11 * 2^j
    let P := 3^k
    let r := ((D + P/2)^((P+1)/2)) % P
    let y := if 3 * min r (P-r) < P then min r (P-r) else max r (P-r)
    let L := Nat.log 3 (2*y^2+1)
    let X := (2*y^2+1-3^L)/2
    0 < D → 2*D < P → 9 ∣ D → (∀ i < k, D/3^i%3 ≤ 1) →
    k ≤ L → L < 2*k → 2*y^2+1 = 2*X+3^L →
    3^(L-1) ≤ X → 2*X < 3^L → X%P = D → IsSquare X →
    ∃ i < L, X/3^i%3 = 2


theorem cube {a : ℕ} (ha : a%3=1) (k : ℕ) :
    a^(3^k) ≡ 1 [MOD 3^(k+1)] := by
  induction k with
  | zero => simpa only [pow_zero,zero_add,pow_one] using (show a ≡ 1 [MOD 3] from ha)
  | succ k ih =>
    let b := a^(3^k)
    have hu : b%3=1 := ih.of_dvd (dvd_pow_self 3 (by omega : k+1≠0))
    have hh : 3∣b^2+b+1 := by
      have hb : b^2%3=1 := by rw [Nat.pow_mod,hu]
      omega
    rw [pow_succ 3 k,pow_mul]
    change b^3 ≡ 1 [MOD 3^(k+1+1)]
    rw [Nat.modEq_iff_dvd,pow_succ 3 (k+1)]
    have h1 : ((3^(k+1):ℕ):ℤ) ∣ 1-(b:ℤ) := by
      simpa using (Nat.modEq_iff_dvd.mp (show b ≡ 1 [MOD 3^(k+1)] from ih))
    have h2 : (3:ℤ)∣(b:ℤ)^2+b+1 := by exact_mod_cast hh
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_pow b,
      show (1:ℤ)-(b:ℤ)^3=(1-b)*((b:ℤ)^2+b+1) by ring]
    exact mul_dvd_mul h1 h2

theorem inverse {k a B : ℕ} (ha : a%3=1) (hb : a<3^k)
    (hs : B ≡ a^2 [MOD 3^k]) :
    B^((3^k+1)/2)%3^k=a := by
  have hp : (3:ℕ)^k%2=1 := by rw [Nat.pow_mod];simp
  have ht := (cube ha k).of_dvd (pow_dvd_pow 3 (by omega : k≤k+1))
  have h1 := hs.pow ((3^k+1)/2)
  rw [←pow_mul,show 2*(((3:ℕ)^k+1)/2)=3^k+1 by omega] at h1
  have h2 := ht.mul_right a
  rw [one_mul] at h2
  rw [pow_succ] at h1
  exact (show B^((3^k+1)/2)%3^k=a%3^k from h1.trans h2).trans (Nat.mod_eq_of_lt hb)

theorem shape {k L x y : ℕ} (hb : 6≤L) (hi : L<2*k)
    (he : 2*y^2+1=2*x^2+3^L) (ht : 3^(L-1)≤x^2) (hs : y^2<3^L) :
    0<y ∧ y<3^k ∧ (3*y<3^k ∨ 3^k<2*y ∧ 3*y<2*3^k) := by
  have hz : 3≤(3:ℕ)^(L-1) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤L-1)
  have hy : 0<y := by
    by_contra! hh
    rw [show y=0 by omega] at he
    omega
  have hkk : 3≤(3:ℕ)^k := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤k)
  have hp : (3:ℕ)^(2*k)=(3^k)^2 := by rw [mul_comm 2 k,pow_mul]
  have hh := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi.le
  rw [hp] at hh
  have hu : y<3^k := by
    by_contra! h0
    have := Nat.pow_le_pow_left h0 2
    omega
  refine ⟨hy,hu,?_⟩
  rcases (by omega : L+2≤2*k ∨ L+1=2*k) with hn|hn
  · have hq := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn
    rw [hp,pow_add] at hq
    left
    by_contra! h0
    have := Nat.pow_le_pow_left h0 2
    nlinarith
  · have hq : (3:ℕ)^L*3=(3^k)^2 := by rw [←pow_succ,hn,hp]
    have h0 : (3:ℕ)^(L-1)*3=3^L := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤L)]
    right
    constructor
    · by_contra! h1
      have := Nat.pow_le_pow_left h1 2
      nlinarith
    · by_contra! h1
      have := Nat.pow_le_pow_left h1 2
      nlinarith


theorem recover {L k x y : ℕ} (hl : 6≤L) (hk : k≤L) (hu : L<2*k)
    (ht : 3^(L-1)≤x^2) (hs : y^2<3^L) (he : 2*y^2+1=2*x^2+3^L)
    (hy : ¬3∣y) :
    let P := 3^k
    let D := x^2%P
    let r := ((D+P/2)^((P+1)/2))%P
    (if 3*min r (P-r)<P then min r (P-r) else max r (P-r))=y := by
  have h0 : 0<k := by omega
  have h3 : 3∣3^k := dvd_pow_self _ h0.ne'
  have ho (i : ℕ) : (3:ℕ)^i%2=1 := by rw [Nat.pow_mod];simp
  have hh : y^2=x^2+3^k/2+3^k*(3^(L-k)/2) := by
    have h1 := ho k
    have h2 := ho (L-k)
    have hL : (3:ℕ)^L=3^k*3^(L-k) := by rw [←pow_add,Nat.add_sub_of_le hk]
    have hg := congrArg (fun z : ℕ => 3^k*z) (show 3^(L-k)=2*(3^(L-k)/2)+1 by omega)
    linarith only [he,hL,hg,show 3^k=2*(3^k/2)+1 by omega]
  have hm : (x^2%3^k+3^k/2) ≡ y^2 [MOD 3^k] := by
    rw [hh]
    unfold Nat.ModEq
    rw [Nat.add_mul_mod_self_left,Nat.mod_add_mod]
  have hw := shape hl hu he ht hs
  let r := (x^2%3^k+3^k/2)^((3^k+1)/2)%3^k
  have hr : r=y ∨ r=3^k-y := by
    rcases (show y%3=1 ∨ y%3=2 by omega) with h1|h1
    · exact .inl (inverse h1 hw.2.1 hm)
    · have h2 : y^2 ≡ (3^k-y)^2 [MOD 3^k] := by
        rw [Nat.modEq_iff_dvd]
        push_cast [hw.2.1.le]
        exact ⟨(3:ℤ)^k-2*y,by ring⟩
      exact .inr (inverse (by omega) (by omega) (hm.trans h2))
  change (if 3*min r (3^k-r)<3^k then min r (3^k-r) else max r (3^k-r))=y
  split <;> omega

theorem inputs {w : List ℕ} (hd : ∀ d∈w,d≤1) :
    2*Nat.ofDigits 3 (w.map (·+1))+1=2*Nat.ofDigits 3 w+3^w.length ∧
    2*Nat.ofDigits 3 w<3^w.length ∧ ∀ i, Nat.ofDigits 3 w/3^i%3≤1 := by
  induction w with
  | nil => simp [Nat.ofDigits]
  | cons a w ih =>
    obtain ⟨he,hs,hc⟩ := ih (fun i hi => hd i (by simp [hi]))
    have ha := hd a (by simp)
    rw [List.map_cons,List.length_cons,Nat.ofDigits_cons,Nat.ofDigits_cons,pow_succ]
    refine ⟨by omega,by omega,?_⟩
    intro i
    cases i with
    | zero => rw [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide : 0<3),
        Nat.div_eq_of_lt (by omega : a<3),zero_add]
      exact hc i

theorem dyadic {L : ℕ} (h : 11≤L) :
    ∃ j : ℕ, 11*2^j≤L ∧ L<2*(11*2^j) := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases hl : L<22
    · exact ⟨0,by omega,by omega⟩
    obtain ⟨j,hj,hb⟩ := ih (L/2) (by omega) (by omega)
    exact ⟨j+1,by rw [pow_succ];omega,by rw [pow_succ];omega⟩


theorem main : H1 → H2 → OMA.R_oeis_a402459_R2_H1_R1.H2 := by
  intro h1 h2 w hl ht hd _ hx hy
  obtain ⟨x,hx⟩ := hx
  obtain ⟨y,hy⟩ := hy
  rw [←sq] at hx hy
  obtain ⟨j,hk,hu⟩ := dyadic hl
  let k := 11*2^j
  let D := x^2%3^k
  have hn : 2≤k := by
    have : 0<(2:ℕ)^j := by positivity
    unfold k;omega
  have top (u : List ℕ) (h : u.getLast?=some 1) :
      3^(u.length-1)≤Nat.ofDigits 3 u := by
    induction u with
    | nil => simp at h
    | cons a u ih =>
      cases u with
      | nil => simp at h; simp [h,Nat.ofDigits]
      | cons b u =>
        have hs := ih (by simpa using h)
        rw [List.length_cons,Nat.add_sub_cancel,List.length_cons,pow_succ',
          Nat.ofDigits_cons]
        rw [List.length_cons,Nat.add_sub_cancel] at hs
        omega
  have htop := top w ht
  rw [hx] at htop
  have inps := inputs hd
  rw [hx,hy] at inps
  obtain ⟨he,hb,hc⟩ := inps
  have hs : y^2<3^w.length := by omega
  have sq3 (t : ℕ) : t^2%3=0 ∨ t^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : t%3=0 ∨ t%3=1 ∨ t%3=2) with h|h|h <;> rw [h] <;> decide
  have := sq3 x
  have := sq3 y
  have h3 : 3∣3^w.length := dvd_pow_self _ (by omega)
  have hy3 : ¬3∣y := by
    intro h
    have := dvd_pow h (by decide : 2≠0)
    omega
  have hx3 : 3∣x := Nat.prime_three.dvd_of_dvd_pow (by omega : 3∣x^2)
  have h9 : 9∣D := Nat.modEq_zero_iff_dvd.mp
    ((show D ≡ x^2 [MOD 3^k] from Nat.mod_mod _ _).of_dvd
      (show 9∣3^k from pow_dvd_pow 3 hn) |>.trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow_of_dvd hx3 2)))
  have hD (i : ℕ) (hi : i<k) : D/3^i%3≤1 := by
    have hh : 3^i*3∣3^k := by rw [←pow_succ];exact pow_dvd_pow _ hi
    unfold D
    rw [←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hh,Nat.mod_mul_right_div_self]
    exact hc _
  have hsize (n Z : ℕ) (hu : Z<3^n) (hd : ∀ i<n, Z/3^i%3≤1) : 2*Z<3^n := by
    induction n generalizing Z with
    | zero => omega
    | succ n ih =>
      have hg := hd 0 (by omega)
      rw [pow_zero,Nat.div_one] at hg
      rw [pow_succ] at hu ⊢
      have hh := ih (Z/3) (by omega) (by
        intro i hi
        rw [Nat.div_div_eq_div_mul,←pow_succ']
        exact hd _ (by omega))
      omega
  have hr := recover (by omega : 6≤w.length) hk hu htop hs he hy3
  have hg : Nat.log 3 (2*y^2+1)=w.length :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ 3 w.length];omega)
  have hz : (2*y^2+1-3^w.length)/2=x^2 := by
    rw [he,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  have hf :
      let P := 3^k
      let r := ((D+P/2)^((P+1)/2))%P
      let b := if 3*min r (P-r)<P then min r (P-r) else max r (P-r)
      let L := Nat.log 3 (2*b^2+1)
      let X := (2*b^2+1-3^L)/2
      k≤L → L<2*k → 2*b^2+1=2*X+3^L → 3^(L-1)≤X → 2*X<3^L → X%P=D →
        IsSquare X → ∃ i<L, X/3^i%3=2 := by
    rcases Nat.eq_zero_or_pos D with h|h
    · rw [h];exact h1 j
    · exact h2 j D h (hsize k D (Nat.mod_lt _ (by positivity)) hD) h9 hD
  dsimp only [k,D] at hf
  dsimp only at hr
  rw [hr,hg,hz] at hf
  obtain ⟨i,_,hh⟩ := hf hk hu he htop hb rfl ⟨x,(sq x)⟩
  have := hc i
  omega

end OMA.R_oeis_a402459_R2_H1_R1_H2_R2
