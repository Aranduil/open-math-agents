import OMAReductions.R_oeis_a402459_R2_H1_R1_H2_R2

-- Reduction of step oeis-a402459.R2.H1.R1.H2.R2.H2
-- Credit: @Magicalliuning

/-!
Reflected middle blocks and a uniform exclusion around scaled squares.
Liuning Peng with OpenAI Codex. The original question is Himesh Neupane's
OEIS A402459. The suffix decoder is from #408857, building on @YizhiJiao
and @walterreade. The square-suffix and distance arguments are adapted from
https://github.com/Magicalliuning/math-research-supplements/tree/435c5c2b48e7992b78e44f99967a5db30142f66c/increments/a402459/square-blocks

A proper square suffix beyond the one-third bound forces an exact reflection.
In that case H1 uses just one small root and its length. The remaining H2
test has no such square suffix and must avoid all the indicated intervals.
-/

namespace OMA.R_oeis_a402459_R2_H1_R1_H2_R2_H2_R1

/-- A half-length reflected word. Its two original blocks must be
r² − floor(P/2) and floor(P/2) + 1 − 2r, respectively. -/
def H1 : Prop :=
  ∀ a r : ℕ,
    let P := 3^a
    let d := r^2-P/2
    let h := P/2+1-2*r
    6≤a → P≤2*r^2+1 → r^2<P → 2*r≤P/2+1 →
    (a%2=0 → 9*d<P) → (a%2=1 → P≤3*d) →
    (∀ i<a, d/3^i%3≤1) → (∀ i<a, h/3^i%3≤1) →
    ¬ IsSquare (d+P*h)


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
    (∀ a r : ℕ, a≤k → a<L → L+2<3*a → D%3^a+3^a/2≠r^2) →
    (∀ s t c : ℕ, 0<s → s+4≤L → y^2≤(t*3^s)^2+c →
      (t*3^s)^2≤y^2+c → 3^(L+s)≤c^2) →
    ∃ i < L, X/3^i%3 = 2

theorem lower {L y : ℕ} (h : (∀ i<L, 1≤y^2/3^i%3)) (k : ℕ) (hk : k≤L) :
    3^k≤2*(y^2%3^k)+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := Nat.mod_add_div (y^2%(3^k*3)) (3^k)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (3^k) (h k hk)
    rw [pow_succ]
    omega

theorem step {L R a y q : ℕ} (hd : (∀ i<L, 1≤y^2/3^i%3)) (hr : R<L) (ha : ¬3∣a)
    (h : y^2+q=a^2*3^R) (hq : 0<q) : 3^R<q := by
  by_contra! hs
  have h1 : a^2%3=1 := by
    rw [Nat.pow_mod]
    rcases (by omega : a%3=1 ∨ a%3=2) with hh|hh <;> rw [hh]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 1≤a^2 by omega)
  have ht3 : t%3=0 := by omega
  rw [ht,add_mul,one_mul] at h
  have hlt : y^2<(t+1)*3^R := by rw [add_mul,one_mul];omega
  have hdiv : y^2/3^R=t := by
    have h0 : 0<3^R := by positivity
    have h2 := (Nat.div_lt_iff_lt_mul h0).mpr hlt
    have h3 := (Nat.le_div_iff_mul_le h0).mpr (by omega : t*3^R≤y^2)
    omega
  have := hd R hr
  omega

theorem positive_gap {L k z y a : ℕ} (hd : (∀ i<L, 1≤z^2/3^i%3)) (hl : 2*k≤L)
    (he : z=a*3^k+y) :
    (3^k)^2+2*y^2≤4*y*z+1 := by
  let q := 2*a*3^k*y+y^2
  have hh := lower hd (2*k) hl
  have h0 : z^2%3^(2*k)=q%3^(2*k) := by
    rw [show z^2=q+a^2*3^(2*k) by unfold q;rw [he,mul_comm 2 k,pow_mul];ring]
    exact Nat.add_mul_mod_self_right _ _ _
  rw [h0,mul_comm 2 k,pow_mul] at hh
  have hv := Nat.mod_le q ((3^k)^2)
  unfold q at *
  linarith only [hh,hv,congrArg (fun t => t*y) he]

theorem negative_gap {L k z y a : ℕ} (hd : (∀ i<L, 1≤z^2/3^i%3)) (hl : 2*k<L)
    (hy : 0<y) (ha : ¬3∣a) (he : z+y=a*3^k) :
    (3^k)^2<2*y*z+y^2 := by
  rw [←pow_mul,mul_comm k 2]
  apply step hd hl ha _ (by positivity)
  rw [mul_comm 2 k,pow_mul,←mul_pow,←he]
  ring

theorem length_pos {L J k z y a : ℕ} (hd : (∀ i<L, 1≤z^2/3^i%3)) (hl : 2*k≤L)
    (hy : 0<y) (hs : y^2<3^J) (ht : z^2<3^L) (he : z=a*3^k+y) :
    4*k≤L+J+2 := by
  have hg := positive_gap hd hl he
  have h1 : ((3:ℕ)^k)^2<4*y*z := by nlinarith
  have hh := Nat.pow_lt_pow_left h1 (by decide : 2≠0)
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc] at hh
  have hu := Nat.mul_le_mul hs.le ht.le
  rw [←pow_add] at hu
  by_contra! hn
  have hb := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show J+L+3≤k*(2*2) by omega)
  rw [pow_add 3 (J+L)] at hb
  linarith only [hh,hu,hb, Nat.zero_le (3^(J+L))]

variable {k J L n z y : ℕ}


theorem signs (hd : (∀ i<L, 1≤z^2/3^i%3)) (hL : 0<L) (hzy : y≤z)
    (he : z^2%3^k=y^2%3^k) : 3^k∣z-y ∨ 3^k∣z+y := by
  have ht := hd 0 hL
  rw [pow_zero,Nat.div_one,Nat.pow_mod] at ht
  have hu : ¬3∣z := by
    intro h
    rw [Nat.mod_eq_zero_of_dvd h] at ht
    contradiction
  have hh : y^2 ≡ z^2 [MOD 3^k] := he.symm
  have hh' := (Nat.modEq_iff_dvd' (Nat.pow_le_pow_left hzy 2)).mp hh
  rw [show z^2-y^2=(z-y)*(z+y) by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hzy
    rw [Nat.add_sub_cancel_left]
    apply Nat.sub_eq_of_eq_add
    ring] at hh'
  by_cases ha : 3∣z+y
  · have ht' : ¬3∣z-y := by omega
    exact .inr (((Nat.prime_three.coprime_iff_not_dvd.mpr ht').pow_left _).dvd_of_dvd_mul_left hh')
  · exact .inl (((Nat.prime_three.coprime_iff_not_dvd.mpr ha).pow_left _).dvd_of_dvd_mul_right hh')

theorem small (hs : y^2<3^J) (ht : z^2<3^L) (hyz : y<z) (hi : L+J+1<4*k) :
    2*y*z+y^2< (3^k)^2 := by
  have h1 : 2*y*z+y^2≤3*y*z := by nlinarith
  have h2 := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_le_of_lt hs.le ht
    (show 0<(3:ℕ)^J by positivity)) (by decide : 0<(3:ℕ)^2)
  have h3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2+(J+L)≤k*(2*2) by omega)
  rw [pow_add,pow_add 3 J,pow_mul 3 k,pow_mul] at h3
  by_contra! hn
  have h4 := Nat.pow_le_pow_left (hn.trans h1) 2
  rw [mul_pow,mul_pow,mul_assoc] at h4
  exact (not_lt.mpr (h3.trans h4)) h2

theorem reflect {k : ℕ} (hd : (∀ i<L, 1≤z^2/3^i%3)) (hs : y^2<3^J) (ht : z^2<3^L) (hj : J<L)
    (hy : 0<y) (hyz : y<z) (hi : L+J+1<4*k) (he : 3^k∣z+y) :
    ∃ n, k≤n ∧ L=2*n ∧ z+y=3^n := by
  by_cases hl : 2*k<L
  · obtain ⟨a,ha⟩ := he
    rw [mul_comm] at ha
    have hv : 3∣a := by
      by_contra hn
      exact (not_lt.mpr (small hs ht hyz hi).le) (negative_gap hd hl hy hn ha)
    obtain ⟨b,hb⟩ := hv
    have hh : 3^(k+1)∣z+y := by
      refine ⟨b,?_⟩
      rw [ha,hb,pow_succ];ring
    obtain ⟨n,h1,h2,h3⟩ := reflect (k:=k+1) hd hs ht hj hy hyz (by omega) hh
    exact ⟨n,by omega,h2,h3⟩
  have hv := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show L≤2*k by omega)
  rw [mul_comm 2 k,pow_mul] at hv
  have hz : z<3^k := by
    by_contra! hn
    exact (not_lt.mpr (hv.trans (Nat.pow_le_pow_left hn 2))) ht
  have heq : z+y=3^k := by
    obtain ⟨b,hb⟩ := he
    rcases (show b=0 ∨ b=1 ∨ 2≤b by omega) with hh|hh|hh
    · rw [hh,mul_zero] at hb;omega
    · simpa [hh] using hb
    · have := Nat.mul_le_mul_left (3^k) hh;omega
  refine ⟨k,le_rfl,?_,heq⟩
  by_contra hn
  have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show J+1≤L by omega)
  have h2 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show L+1≤2*k by omega)
  rw [pow_succ] at h1
  rw [pow_succ,mul_comm 2 k,pow_mul,← heq] at h2
  nlinarith [sq_nonneg ((z:ℤ)-y)]
termination_by L-2*k
decreasing_by omega

theorem separation (hd : (∀ i<L, 1≤z^2/3^i%3)) (hs : y^2<3^J) (ht : z^2<3^L) (hj : J<L)
    (hy : 0<y) (hyz : y<z) (he : z^2%3^k=y^2%3^k) :
    4*k≤L+J+2 ∨ ∃ n, k≤n ∧ L=2*n ∧ z+y=3^n := by
  rcases signs hd (by omega) hyz.le he with hh|hh
  · left
    have ht' : 2*k≤L := by
      by_contra! hn
      have h1 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hn.le
      rw [mul_comm 2 k,pow_mul] at h1
      have h2 := Nat.le_of_dvd (by omega : 0<z-y) hh
      have h3 := Nat.pow_le_pow_left (show 3^k≤z by omega) 2
      omega
    obtain ⟨a,ha⟩ := hh
    rw [mul_comm] at ha
    exact length_pos hd ht' hy hs ht (by omega : z=a*3^k+y)
  · by_cases hi : 4*k≤L+J+1
    · exact .inl (by omega)
    · exact .inr (reflect hd hs ht hj hy hyz (by omega) hh)

theorem suffix (hd : (∀ i<L, 1≤z^2/3^i%3)) (ht : z^2<3^L) (hk : 0<k) (hl : k<L)
    (he : z^2%3^k=y^2) :
    3*k≤L+2 ∨ L=2*k ∧ z+y=3^k := by
  have hs := Nat.mod_lt (z^2) (by positivity : 0<(3:ℕ)^k)
  rw [he] at hs
  have hz := lower hd k hl.le
  rw [he] at hz
  have hp : 1<(3:ℕ)^k := Nat.one_lt_pow (by omega) (by decide)
  have hy : 0<y := by nlinarith
  have h1 := lower hd (k+1) hl
  have h2 := Nat.mod_le (z^2) (3^(k+1))
  rw [pow_succ 3 k] at h1 h2
  have hyz : y<z := by nlinarith
  have he' : z^2%3^k=y^2%3^k := by rw [he,Nat.mod_eq_of_lt hs]
  rcases separation hd hs ht hl hy hyz he' with hc|⟨n,hn,hL,hh⟩
  · exact .inl (by omega)
  have hnk : n=k := by
    by_contra! hn'
    have h3 := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show k+1≤n by omega)
    rw [pow_succ] at h3
    have e1 : z^2=y^2+3^n*(z-y) := by
      rw [←hh];nlinarith [congrArg (fun v => (z+y)*v) (Nat.sub_add_cancel hyz.le)]
    have e2 := lower hd n (by omega)
    rw [e1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : y^2<3^n)] at e2
    omega
  exact .inr (by subst n;exact ⟨hL,hh⟩)

variable {P T a b c s : ℕ}


theorem interval (hT : 9∣T) (hp : 81*P≤T) (ht : 5*T≤6*z^2+3)
    (hb : P≤3*b^2) (h₁ : z^2≤a^2+c) (h₂ : a^2≤z^2+c)
    (he : z=a+b ∨ a=z+b) :
    P*T≤c^2 := by
  by_contra! hn
  have h9 : 9*c+6≤T := by
    by_contra! h
    have hu : 9*c<T := by
      by_contra! hc
      linarith only [Nat.pow_le_pow_left hc 2,hn,Nat.mul_le_mul_right T hp]
    omega
  have h3 : 3*T≤(z+a)^2 := by
    rcases he with he|he
    · subst z
      nlinarith only [h₁,ht,h9,Nat.zero_le (a*b)]
    · subst a
      nlinarith only [h₂,ht,h9,Nat.zero_le (z*b)]
  have h4 : b*(z+a)≤c := by
    rcases he with he|he
    · subst z;linarith only [h₁]
    · subst a;linarith only [h₂]
  have h5 := Nat.pow_le_pow_left h4 2
  rw [mul_pow] at h5
  linarith only [h5,Nat.mul_le_mul_right T hb,Nat.mul_le_mul_left (b^2) h3,hn]

theorem distance (hd : (∀ i<L, 1≤z^2/3^i%3)) (ht : 5*3^L≤6*z^2+3)
    (hs : 0<s) (hl : s+4≤L)
    (h₁ : z^2≤(a*3^s)^2+c) (h₂ : (a*3^s)^2≤z^2+c) :
    3^(L+s)≤c^2 := by
  let P := (3:ℕ)^s
  have hp := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hl
  rw [add_comm s 4,pow_add] at hp
  have hP : 3≤P := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 1 ≤ s from hs)
  obtain ⟨b,he⟩ : ∃ b, z=a*P+b ∨ a*P=z+b := by
    rcases le_total (a*P) z with h|h
    · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h;exact ⟨b,Or.inl hb⟩
    · obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h;exact ⟨b,Or.inr hb⟩
  have hmod : z^2%P=b^2%P := by
    rcases he with he|he
    · rw [show z^2=b^2+P*(a^2*P+2*a*b) by rw [he];ring,Nat.add_mul_mod_self_left]
    · have he' : z^2+P*(2*a*b)=b^2+P*(a^2*P) := by
        linarith only [congrArg (fun t => t^2) he,congrArg (fun t => 2*b*t) he]
      simpa only [Nat.add_mul_mod_self_left] using congrArg (fun t => t%P) he'
  have hw : P≤2*(z^2%P)+1 := lower hd s (by omega)
  rw [hmod] at hw
  have hh := Nat.mod_le (b^2) P
  rw [add_comm L s,pow_add]
  have hT : 9∣3^L := pow_dvd_pow 3 (show 2≤L by omega)
  have hb : P≤3*b^2 := by omega
  exact interval hT hp ht hb h₁ h₂ he

variable {X Y : ℕ}


theorem digits (he : 2*Y+1=2*X+3^L) (hc : ∀ i<L, X/3^i%3≤1) :
    ∀ i<L, 1≤Y/3^i%3 := by
  induction L generalizing X Y with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ L ih =>
    have h0 := hc 0 (by omega)
    rw [pow_zero,Nat.div_one] at h0
    rw [pow_succ] at he
    have hh : 2*(Y/3)+1=2*(X/3)+3^L := by omega
    have ht (i : ℕ) (hi : i<L) : X/3/3^i%3≤1 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ']
      exact hc _ (by omega)
    intro i hi
    cases i with
    | zero => rw [pow_zero,Nat.div_one];omega
    | succ i =>
      rw [pow_succ',←Nat.div_div_eq_div_mul]
      exact ih hh ht _ (by omega)

theorem half (hc : ∀ i<L, X/3^i%3≤1) (ha : a≤L) : 2*(X%3^a)<3^a := by
  induction a with
  | zero => simp [Nat.mod_one]
  | succ a ih =>
    have ht := Nat.mod_add_div (X%(3^a*3)) (3^a)
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self] at ht
    have h1 := ih (by omega)
    have h2 := Nat.mul_le_mul_left (3^a) (hc a ha)
    rw [mul_one] at h2
    rw [pow_succ];omega

theorem shift_low (he : 2*z^2+1=2*X+3^L) (hc : ∀ i<L, X/3^i%3≤1) (ha : a≤L) :
    z^2%3^a=X%3^a+3^a/2 := by
  let P := (3:ℕ)^a
  have hz : (∀ i<L, 1≤z^2/3^i%3) := digits he hc
  have h1 : P≤2*(z^2%P)+1 := lower hz _ ha
  have h2 : 2*(X%P)<P := half hc ha
  have h3 := Nat.mod_lt (z^2) (by unfold P;positivity : 0<P)
  have ho : P%2=1 := by unfold P;rw [Nat.pow_mod];simp
  have hh : 2*(z^2%P)+1 ≡ 2*(X%P) [MOD P] := by
    have hv : z^2%P ≡ z^2 [MOD P] := Nat.mod_mod _ _
    have hu : X%P ≡ X [MOD P] := Nat.mod_mod _ _
    apply ((hv.mul_left 2).add_right 1).trans
    rw [he]
    have h0 : 3^L ≡ 0 [MOD P] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ ha)
    simpa only [add_zero] using ((hu.symm.mul_left 2).add h0)
  change (2*(z^2%P)+1)%P=(2*(X%P))%P at hh
  rw [Nat.mod_eq_of_lt h2,Nat.mod_eq_sub_mod h1,
    Nat.mod_eq_of_lt (by omega : 2*(z^2%P)+1-P<P)] at hh
  change z^2%P=X%P+P/2
  omega

variable {t r : ℕ}


/-- The complemented upper block enforces this bound at every cut. -/
theorem corner (hd : (∀ i<2*a, 1≤z^2/3^i%3)) (hr : r^2<3^a) (he : z+r=3^a)
    (ht : t≤a) (hv : 2*r≤3^t) : 4*r≤3^t+1 := by
  let P := (3:ℕ)^a
  let V := (3:ℕ)^t
  have hP : 0<P := by unfold P;positivity
  have hV : 0<V := by unfold V;positivity
  change r^2<P at hr
  change z+r=P at he
  change 2*r≤V at hv
  have hz := lower hd (a+t) (by omega)
  rw [pow_add] at hz
  change P*V≤2*(z^2%(P*V))+1 at hz
  obtain ⟨j,hj⟩ := show V∣P from pow_dvd_pow _ ht
  have hj1 : 1≤j := by
    by_contra! hn
    have hj0 : j=0 := by omega
    rw [hj0,mul_zero] at hj;omega
  have h1 : P=V*(j-1)+V := by
    have := congrArg (fun v => V*v) (Nat.sub_add_cancel hj1)
    linarith only [this,hj]
  have h2 : z^2=(P*(V-2*r)+r^2)+P*V*(j-1) := by
    linarith only [congrArg (fun v => v*P) h1,congrArg (fun v => P*v) (Nat.sub_add_cancel hv),
      congrArg (fun v => v^2) he,congrArg (fun v => v*r) he]
  rw [h2,Nat.add_mul_mod_self_left] at hz
  have hu := Nat.mod_le (P*(V-2*r)+r^2) (P*V)
  change 4*r≤V+1
  by_contra! hn
  linarith only [hz,hu,show r^2+1≤P from hr,
    Nat.mul_le_mul_left P (show V+2≤4*r by omega),
    congrArg (fun v => P*v) (Nat.sub_add_cancel hv)]

theorem parity {D : ℕ} (hd : (∀ i<2*a, 1≤z^2/3^i%3))
    (hm : 3*D<3^a → 6*D<3^a)
    (he : z+r=3^a) (hr : r^2<3^a) (hs : 2*r^2+1=2*D+3^a) (ha : 5≤a) :
    (a%2=0 → 9*D<3^a) ∧ (a%2=1 → 3^a≤3*D) := by
  let j := a/2
  let Q := (3:ℕ)^j
  have hv : 2*r≤3*Q → 4*r≤3*Q+1 := by
    intro hh
    have hQ : 3*Q=3^(j+1) := by unfold Q;rw [pow_succ']
    rw [hQ] at hh ⊢
    exact corner hd hr he (by unfold j;omega) hh
  constructor
  · intro h
    have hP : (3:ℕ)^a=Q^2 := by unfold Q;rw [←pow_mul,show j*2=a by unfold j;omega]
    have hQ : 27≤Q := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 3≤j by unfold j;omega)
    have h1 : r<Q := by
      by_contra! hn
      exact (not_lt.mpr (Nat.pow_le_pow_left hn 2)) (hr.trans_eq hP)
    have h2 := hv (by omega)
    linarith only [hs,hP,hQ,Nat.pow_le_pow_left hQ 2,Nat.pow_le_pow_left h2 2,
      Nat.mul_le_mul_right Q hQ]
  · intro h
    have hP : (3:ℕ)^a=3*Q^2 := by
      unfold Q;rw [←pow_mul,←pow_succ',show j*2+1=a by unfold j;omega]
    have hQ : 9≤Q := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show 2≤j by unfold j;omega)
    have h1 : Q<r := by
      by_contra! hn
      linarith only [hs,hP,Nat.zero_le D,Nat.pow_le_pow_left hn 2,Nat.pow_le_pow_left hQ 2]
    have h2 : 3*Q<2*r := by by_contra! h3;have := hv h3;omega
    by_contra! hn
    linarith only [hs,hP,hm hn,Nat.pow_le_pow_left h2.le 2,Nat.zero_le (Q^2)]

theorem middle_case (h : H1) {L k a X D z r : ℕ}
    (hl : k≤L) (he : 2*z^2+1=2*X+3^L) (hs : 2*X<3^L)
    (heD : X%3^k=D) (hx : IsSquare X)
    (hc : ∀ i<L, X/3^i%3≤1) (ha : a≤k) (ha' : a<L)
    (hgap : L+2<3*a) (hv : D%3^a+3^a/2=r^2) (hk : 11≤k) : False := by
  have hD : X%3^a=D%3^a := by rw [←heD,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ ha)]
  have h3 : z^2%3^a=r^2 := by rw [shift_low he hc (by omega : a≤L),hD,hv]
  have hz : ∀ i<L, 1≤z^2/3^i%3 := digits he hc
  have ht : z^2<3^L := by omega
  have hr := Nat.mod_lt (z^2) (by positivity : 0<(3:ℕ)^a)
  rw [h3] at hr
  obtain ⟨hL,hz'⟩ := (suffix hz ht (by omega : 0<a) ha' h3).resolve_left (by omega)
  have ho : 3^a%2=1 := by rw [Nat.pow_mod];simp
  have hm : 3*(D%3^a)<3^a → 6*(D%3^a)<3^a := by
    intro hn
    have ht' : 3^a=3^(a-1)*3 := by rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤a)]
    have hh := half hc (show a-1≤L by omega)
    have hu : D%3^a%3^(a-1)=X%3^(a-1) := by
      rw [←hD,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : a-1≤a))]
    rw [Nat.mod_eq_of_lt (by omega : D%3^a<3^(a-1))] at hu
    omega
  rw [hL] at hz
  have hp := parity hz hm hz' hr (by omega) (by omega)
  have hu : X=D%3^a+3^a*(X/3^a) := by rw [←hD,Nat.mod_add_div]
  have hb : X/3^a+2*r=3^a/2+1 := by
    rw [hL,mul_comm 2 a,pow_mul] at he
    apply Nat.eq_of_mul_eq_mul_left (show 0<2*3^a by positivity)
    have hq : 2*(3^a/2)+1=3^a := by omega
    linarith only [hu,he,congrArg (fun n => n^2) hz',congrArg (fun n => n*r) hz',
      congrArg (fun n => n*3^a) hq,show 2*r^2+1=2*(D%3^a)+3^a by omega]
  have hu' : r^2-3^a/2=D%3^a := by omega
  have hb' : 3^a/2+1-2*r=X/3^a := Nat.sub_eq_of_eq_add hb.symm
  apply h a r (by omega) (by omega) hr (by omega)
  · rw [hu'];exact hp.1
  · rw [hu'];exact hp.2
  · rw [hu',←hD]
    intro i hi
    have hh : 3^i*3∣3^a := by rw [←pow_succ];exact pow_dvd_pow _ hi
    rw [←Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hh,Nat.mod_mul_right_div_self]
    exact hc i (by omega)
  · rw [hb']
    intro i hi
    rw [Nat.div_div_eq_div_mul,←pow_add]
    exact hc (a+i) (by omega)
  · rw [hu',hb',←hu];exact hx

theorem dispatch (h : H1) {L k X D z : ℕ} (hk : 11≤k) (hl : k≤L)
    (he : 2*z^2+1=2*X+3^L) (ht : 3^(L-1)≤X) (hs : 2*X<3^L)
    (hd : X%3^k=D) (hx : IsSquare X)
    (core : (∀ a r : ℕ, a≤k → a<L → L+2<3*a → D%3^a+3^a/2≠r^2) →
      (∀ s t c : ℕ, 0<s → s+4≤L → z^2≤(t*3^s)^2+c →
        (t*3^s)^2≤z^2+c → 3^(L+s)≤c^2) →
      ∃ i<L, X/3^i%3=2) :
    ∃ i<L, X/3^i%3=2 := by
  by_contra! hn
  have hc : ∀ i<L, X/3^i%3≤1 := fun i hi => by have := hn i hi;omega
  have hT : 3^L≤3*X := by
    apply le_trans _ (Nat.mul_le_mul_left 3 ht)
    rw [←pow_succ',Nat.sub_add_cancel (by omega : 1≤L)]
  have hg : ∀ i<L, 1≤z^2/3^i%3 := digits he hc
  obtain ⟨i,hi,hf⟩ := core
    (fun _ _ ha ha' hgap hv => middle_case h hl he hs hd hx hc ha ha' hgap hv hk)
    (fun _ _ _ hf hr h₁ h₂ => distance hg (by omega) hf hr h₁ h₂)
  exact hn i hi hf

theorem main : H1 → H2 → OMA.R_oeis_a402459_R2_H1_R1_H2_R2.H2 := by
  intro h₁ h₂ j D
  dsimp only
  intro hd hd' h9 hD hl hu he ht hs hh hx
  have hk : 11≤11*2^j := Nat.le_mul_of_pos_right _ (by positivity)
  exact dispatch h₁ hk hl he ht hs hh hx (h₂ j D hd hd' h9 hD hl hu he ht hs hh hx)

end OMA.R_oeis_a402459_R2_H1_R1_H2_R2_H2_R1
