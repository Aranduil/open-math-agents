import OMAReductions.R_oeis_a177356_R2

-- Reduction oeis-a177356.R2.H1.R2 of step oeis-a177356.R2.H1
-- Credit: @Daikine-yurp
-- Credit: @Gallium71 for the parent reduction and restart lemma.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/198968
-- Source: https://oeis.org/A177356
-- Related work on histories in base two by Henry He
-- Source: https://doi.org/10.5281/zenodo.25295580

/-!
The launch layers used below satisfy n ≡ -2 modulo 32. The only tested
seeds are in the first 1/32 of the layer, in residue class 1 modulo 32.
Both restrictions can be made arbitrarily strong. The layer sets in the
two questions may be disjoint.

The key lemma is `steer`. Fix a precision k. For one offset d independent
of the initial data, every earlier trajectory agrees from layer n+d on
with a trajectory from this small test set, whenever 2^d divides n+d.
A backward step at an aligned layer produces two launches with the same
endpoint. If the distance between the launches is odd, this increases
the number of available residue classes modulo a power of two until
all classes are represented. The recursion in `ladder` arranges enough
such steps, with room for the necessary changes of launch.

H2 forces any surviving orbit to tend to infinity. H1 forces bounded
values arbitrarily far out. A visit before the meeting time costs at
most a fixed factor of 2^d, which is why d is chosen before the bound.
-/

namespace OMA.R_oeis_a177356_R2_H1_R2

open Finset OMA.S_oeis_a177356

/-- For one precision, there are arbitrarily late aligned layers at each allowed
    offset where every tested launch eventually enters a common bounded set.
    The bound can depend on the offset. -/
def H1 : Prop :=
  ∃ k : ℕ, 5 ≤ k ∧ ∀ d ≥ k, d ≡ 2 [MOD 2^k] →
    ∃ B : ℕ, ∀ L : ℕ, ∃ n > L, 2^d ∣ n+d ∧
      ∀ x : ℕ, 2^k*x<n → x ≡ 1 [MOD 2^k] → ∃ t : ℕ, rumorSeq 2 n x t ≤ B

/-- For each positive value, a possibly different precision suffices to
    exclude infinitely many visits by any tested launch, again on a
    cofinal set of aligned layers. -/
def H2 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ k : ℕ, 5 ≤ k ∧ ∀ d ≥ k, d ≡ 2 [MOD 2^k] →
    ∀ L : ℕ, ∃ n > L, 2^d ∣ n+d ∧
      ∀ x : ℕ, 2^k*x<n → x ≡ 1 [MOD 2^k] →
        ∃ T : ℕ, ∀ t ≥ T, rumorSeq 2 n x t ≠ r

/-! ## Moving the launch without changing the intervening quotients -/

theorem split {n x : ℕ} (xl : x ≤ n) (t : ℕ) :
    2*rumorSeq 2 n x t = rumorSeq 2 n x (t+1) ∨
    2*rumorSeq 2 n x t = rumorSeq 2 n x (t+1)+(n+t+1) := by
  have h : rumorSeq 2 n x t ≤ t+n := by
    cases t with
    | zero => simpa [rumorSeq] using xl
    | succ t => rw [rumorSeq];exact (Nat.mod_lt _ (by omega)).le
  let m := t+1+n
  let u := 2*rumorSeq 2 n x t
  have l : u/m < 2 := (Nat.div_lt_iff_lt_mul (by unfold m;omega)).mpr
    (by unfold u m;omega)
  have e := Nat.div_add_mod u m
  rw [rumorSeq]
  change u = u%m ∨ u = u%m+(n+t+1)
  have : m=n+t+1 := by unfold m;omega
  have nn := Nat.zero_le (u/m)
  rcases (by omega : u/m=0 ∨ u/m=1) with h0|h1
  · rw [h0,mul_zero,zero_add] at e
    exact Or.inl e.symm
  rw [h1,mul_one] at e
  omega

theorem margin {n x d t : ℕ} (xl : x ≤ n)
    (a : rumorSeq 2 n x (t+1)+2^(t+1)*(d+1) ≤ n+(t+1)+1) :
    rumorSeq 2 n x t+2^t*(d+1) ≤ n+t+1 := by
  rw [pow_succ',mul_assoc] at a
  have := split xl t
  omega

/-- A final margin suffices to raise the launch by d. -/
theorem add_delta {n x d : ℕ} (xl : x ≤ n) (t : ℕ)
    (a : rumorSeq 2 n x t + 2^t*(d+1) ≤ n+t+1) :
    x+d ≤ n ∧ rumorSeq 2 n (x+d) t = rumorSeq 2 n x t + 2^t*d := by
  induction t with
  | zero =>
    simp only [rumorSeq,pow_zero,one_mul] at a ⊢
    exact ⟨by omega,trivial⟩
  | succ t ih =>
    obtain ⟨l,e⟩ := ih (margin xl a)
    refine ⟨l,?_⟩
    have sp := split xl t
    have p : 2 ≤ 2^(t+1) := by rw [pow_succ']; exact Nat.le_mul_of_pos_right _ (by positivity)
    rw [Nat.mul_succ] at a
    have lt : rumorSeq 2 n x (t+1)+2^(t+1)*d < t+1+n := by omega
    rw [rumorSeq,e,mul_add,←mul_assoc,←pow_succ']
    rcases sp with h|h
    · rw [h,Nat.mod_eq_of_lt lt]
    rw [h,show n+t+1=t+1+n by omega,add_right_comm,Nat.add_mod_right,Nat.mod_eq_of_lt lt]

theorem sub_delta {n x d : ℕ} (xl : x ≤ n) (t : ℕ)
    (a : 2^t*d ≤ rumorSeq 2 n x t) :
    ∃ y ≤ n, rumorSeq 2 n y t + 2^t*d = rumorSeq 2 n x t := by
  induction t with
  | zero =>
    simp only [rumorSeq,pow_zero,one_mul] at *
    exact ⟨x-d,by omega,by omega⟩
  | succ t ih =>
    have sp := split xl t
    have w : 2^(t+1)*d = 2*(2^t*d) := by rw [pow_succ',mul_assoc]
    obtain ⟨y,l,e⟩ := ih (by omega)
    have next := split l t
    have z : rumorSeq 2 n y (t+1) < t+1+n := by rw [rumorSeq];exact Nat.mod_lt _ (by omega)
    have u : rumorSeq 2 n x (t+1) < t+1+n := by rw [rumorSeq];exact Nat.mod_lt _ (by omega)
    exact ⟨y,l,by omega⟩

theorem earlier_margin {n x t j : ℕ} (xl : x ≤ n) (jt : j ≤ t)
    (a : rumorSeq 2 n x t+2^t ≤ n+t+1) :
    rumorSeq 2 n x j+2^j ≤ n+j+1 := by
  induction t, jt using Nat.le_induction with
  | base => exact a
  | succ t _ ih =>
    apply ih
    simpa only [zero_add,mul_one] using
      (margin (d:=0) xl (t:=t) (by simpa only [zero_add,mul_one] using a))

/-! ## Two preimages at an aligned layer -/

theorem lift_low {n x t d : ℕ} (xl : x ≤ n) (al : n+(t+1)=2^(t+1)*d) :
    ∃ y ≤ n, 2*rumorSeq 2 n y t=rumorSeq 2 n x (t+1) := by
  rw [pow_succ',mul_assoc] at al
  rcases split xl t with e|e
  · exact ⟨x,xl,e⟩
  obtain ⟨y,yl,yv⟩ := sub_delta (d:=d) xl t (by omega)
  exact ⟨y,yl,by omega⟩

theorem raise_low {n y t d : ℕ} (yl : y ≤ n) (al : n+(t+1)=2^(t+1)*d)
    (room : 2*rumorSeq 2 n y t+2^(t+1) ≤ n+(t+1)+1) :
    y+d ≤ n ∧ rumorSeq 2 n y (t+1)=2*rumorSeq 2 n y t ∧
    rumorSeq 2 n (y+d) (t+1)=2*rumorSeq 2 n y t := by
  rw [pow_succ',mul_assoc] at al
  have p : 0 < (2:ℕ)^t := by positivity
  rw [pow_succ'] at room
  have lt : 2*rumorSeq 2 n y t < t+1+n := by omega
  obtain ⟨l,e⟩ := add_delta (d:=d) yl t (by rw [Nat.mul_succ];omega)
  refine ⟨l,?_,?_⟩
  · rw [rumorSeq,Nat.mod_eq_of_lt lt]
  rw [rumorSeq,e,mul_add,←al,show n+(t+1)=t+1+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt lt]

theorem stay_equal {n x y h t : ℕ} (ht : h ≤ t)
    (e : rumorSeq 2 n x h=rumorSeq 2 n y h) : rumorSeq 2 n x t=rumorSeq 2 n y t := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [←OMA.R_oeis_a177356_R2.restart,←OMA.R_oeis_a177356_R2.restart,e]

/-! ## Growing the set of launch residues by a translation -/

theorem full_by_translation {m s : ℕ} {u : Finset ℕ}
    (cs : s.Coprime m) (ne : u.Nonempty) (sub : u ⊆ range m)
    (closed : ∀ x ∈ u, (x+s)%m ∈ u) : m ≤ u.card := by
  obtain ⟨x,hx⟩ := ne
  have seq : ∀ i, (x+s*i)%m ∈ u := by
    intro i
    induction i with
    | zero => simpa only [mul_zero,add_zero,Nat.mod_eq_of_lt (mem_range.mp (sub hx))] using hx
    | succ i ih =>
      rw [Nat.mul_succ,←add_assoc,←Nat.mod_add_mod]
      exact closed _ ih
  rw [←card_range m]
  apply card_le_card_of_injOn (fun i => (x+s*i)%m)
  · intro i _
    exact seq i
  intro i hi j hj e
  have z : x+s*i ≡ x+s*j [MOD m] := e
  exact (Nat.ModEq.cancel_left_of_coprime cs.symm.gcd_eq_one
    (Nat.ModEq.add_left_cancel' x z)).eq_of_lt_of_lt (mem_range.mp hi) (mem_range.mp hj)

theorem bank_grows {m s : ℕ} {u v : Finset ℕ}
    (cs : s.Coprime m) (ne : u.Nonempty) (sub : u ⊆ range m)
    (kept : u ⊆ v) (shifted : ∀ x ∈ u, (x+s)%m ∈ v) :
    min m (u.card+1) ≤ v.card := by
  by_cases stable : v ⊆ u
  · have f := full_by_translation cs ne sub (fun x hx => stable (shifted x hx))
    exact (min_le_left _ _).trans (f.trans (card_le_card kept))
  exact (min_le_right _ _).trans (card_lt_card ⟨kept,stable⟩)

/-- The next alignment, spaced exactly one power of two later, forces
    the current shift to be odd. -/
theorem odd_step {n j : ℕ} (i : ℕ)
    (al : 2^(j+2^(j+1)+1) ∣ n+(j+2^(j+1)+1)) :
    ∃ d, n+(j+1)=2^(j+1)*d ∧ d.Coprime (2^i) := by
  have pos : 0 < (2:ℕ)^(j+1) := by positivity
  rw [show n+(j+2^(j+1)+1)=n+(j+1)+2^(j+1) by omega] at al
  obtain ⟨d,e⟩ := (Nat.dvd_add_left (dvd_refl ((2:ℕ)^(j+1)))).mp
    ((Nat.pow_dvd_pow 2 (show j+1 ≤ j+2^(j+1)+1 by omega)).trans al)
  have z := (Nat.pow_dvd_pow 2 (show j+1+1 ≤ j+2^(j+1)+1 by omega)).trans al
  rw [e,←Nat.mul_succ,pow_succ] at z
  obtain ⟨w,ew⟩ := z
  have even : 2 ∣ d+1 := ⟨w,Nat.eq_of_mul_eq_mul_left pos (ew.trans (mul_assoc _ _ _))⟩
  have cop : d.Coprime 2 := Nat.eq_one_of_dvd_one
    ((Nat.dvd_add_right (Nat.gcd_dvd_left d 2)).mp ((Nat.gcd_dvd_right d 2).trans even))
  exact ⟨d,e,cop.pow_right _⟩

/-- Pull back to the lower preimage. Each of its launches provides two
    launches for the later endpoint. -/
theorem widen {n j t i x : ℕ} (xl : x ≤ n) (jt : j+1 ≤ t)
    (room : rumorSeq 2 n x t+2^t ≤ n+t+1)
    {d : ℕ} (al : n+(j+1)=2^(j+1)*d) (co : d.Coprime (2^i)) :
    ∃ w ≤ n, rumorSeq 2 n w j+2^j ≤ n+j+1 ∧
      min (2^i) ((((range (n+1)).filter fun y =>
        rumorSeq 2 n y j=rumorSeq 2 n w j).image (fun y => y%2^i)).card+1) ≤
      (((range (n+1)).filter fun y =>
        rumorSeq 2 n y t=rumorSeq 2 n x t).image (fun y => y%2^i)).card := by
  have early := earlier_margin xl jt room
  obtain ⟨w,wl,ev⟩ := lift_low xl al
  refine ⟨w,wl,by rw [pow_succ'] at early;omega,?_⟩
  let u := ((range (n+1)).filter fun y =>
    rumorSeq 2 n y j=rumorSeq 2 n w j).image (fun y => y%2^i)
  let v := ((range (n+1)).filter fun y =>
    rumorSeq 2 n y t=rumorSeq 2 n x t).image (fun y => y%2^i)
  have ne : u.Nonempty := ⟨_,mem_image.mpr ⟨w,mem_filter.mpr
    ⟨mem_range.mpr (by omega),rfl⟩,rfl⟩⟩
  have sub : u ⊆ range (2^i) := by
    intro a ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  have both : ∀ a ∈ u, a ∈ v ∧ (a+d)%2^i ∈ v := by
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨yr,ye⟩ := mem_filter.mp hy
    have yl := mem_range.mp yr
    have e : 2*rumorSeq 2 n y j=rumorSeq 2 n x (j+1) := by rw [ye,ev]
    obtain ⟨l,e₁,e₂⟩ := raise_low (show y ≤ n by omega) al (by rw [e];exact early)
    refine ⟨mem_image.mpr ⟨y,mem_filter.mpr ⟨yr,stay_equal jt (e₁.trans e)⟩,rfl⟩,?_⟩
    rw [Nat.mod_add_mod]
    exact mem_image.mpr ⟨y+d,mem_filter.mpr ⟨mem_range.mpr (by omega),
      stay_equal jt (e₂.trans e)⟩,rfl⟩
  exact bank_grows co ne sub (v:=v) (fun {_} ha => (both _ ha).1) (fun a ha => (both a ha).2)

/-- Each repetition increases the lower bound by one until every
    residue is available. The observation time is independent of n. -/
theorem ladder (i a r : ℕ) (ai : i ≤ a) :
    ∃ t ≥ a, t ≡ a [MOD 2^i] ∧
      ∀ n : ℕ, 2^(t+1) ∣ n+(t+1) → ∀ x ≤ n,
        rumorSeq 2 n x t+2^t ≤ n+t+1 →
        min (2^i) (r+1) ≤ (((range (n+1)).filter fun y =>
          rumorSeq 2 n y t=rumorSeq 2 n x t).image (fun y => y%2^i)).card := by
  induction r with
  | zero =>
    refine ⟨a,le_rfl,Nat.ModEq.refl _,?_⟩
    intro n _ x xl _
    exact (min_le_right _ _).trans (card_pos.mpr ⟨_,mem_image.mpr
      ⟨x,mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩,rfl⟩⟩)
  | succ r ih =>
    obtain ⟨j,ja,eq,prev⟩ := ih
    have pos : 0 < (2:ℕ)^(j+1) := by positivity
    have md : 2^(j+1) ≡ 0 [MOD 2^i] :=
      Nat.modEq_zero_iff_dvd.mpr (Nat.pow_dvd_pow _ (by omega))
    refine ⟨j+2^(j+1),by omega,(md.add_left j).trans eq,?_⟩
    intro n al x xl room
    obtain ⟨d,alj,co⟩ := odd_step i al
    obtain ⟨w,wl,sm,inc⟩ := widen xl (show j+1 ≤ j+2^(j+1) by omega) room alj co
    have lower := prev n ⟨d,alj⟩ w wl sm
    omega

/-! ## Prescribing small launches -/

theorem unwrapped {n x : ℕ} (l : ℕ) (small : 2^l*x<n+l) :
    rumorSeq 2 n x l=2^l*x := by
  induction l with
  | zero => simp [rumorSeq]
  | succ l ih =>
    rw [pow_succ',mul_assoc] at small ⊢
    by_cases nz : 0 < n+l
    · rw [rumorSeq,ih (by omega),Nat.mod_eq_of_lt (by omega)]
    have xz : x=0 := by
      have := Nat.le_mul_of_pos_left x (by positivity : 0 < (2:ℕ)^l)
      omega
    simp [show l=0 by omega,xz,rumorSeq]

/-- A multiple of 2^l with the right residue gives an initial segment
    with l doublings and no modular wrap. Odd l excludes the top endpoint. -/
theorem prescribe {k l n u : ℕ} (kl : k+1 ≤ l) (ln : l < n) (ne : n%2=0)
    (lo : l%2=1) (ul : u ≤ n+l) (m : u ≡ 2^l [MOD 2^(l+k)]) :
    ∃ x, 2^k*x < n ∧ x ≡ 1 [MOD 2^k] ∧ rumorSeq 2 n x l=u := by
  rw [pow_add] at m
  have ud := Nat.modEq_zero_iff_dvd.mp
    ((m.of_dvd (Nat.dvd_mul_right _ _)).trans Nat.modulus_modEq_zero)
  have ue : 2 ∣ u :=
    (Nat.pow_dvd_pow 2 (show 1 ≤ l by omega)).trans ud
  have lt : u < n+l := by omega
  obtain ⟨x,ex⟩ := ud
  rw [ex] at m lt ⊢
  have dbl := Nat.mul_le_mul_right x
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) kl)
  rw [pow_succ',mul_assoc] at dbl
  refine ⟨x,by omega,?_,unwrapped l lt⟩
  apply Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^l ≠ 0)
  rwa [mul_one]

/-- Transfer any earlier trajectory to a small launch in residue class
    1 modulo 2^k. Both starting layers refer to the same absolute time. -/
theorem steer (k : ℕ) (hk : 5 ≤ k) :
    ∃ d ≥ k, d ≡ 2 [MOD 2^k] ∧
      ∀ n > d, 2^d ∣ n+d → ∀ s < n, ∀ z : ℕ, ∃ x,
        2^k*x<n ∧ x ≡ 1 [MOD 2^k] ∧
        rumorSeq 2 n x d = rumorSeq 2 s z (n-s+d) := by
  let l := 2*k+1
  let i := l+k
  let v := 2^i*(i+l+1)
  let a := v+2-(l+1)
  have big : i+l+1 ≤ v := Nat.le_mul_of_pos_left _ (by positivity)
  have aeq : l+(a+1)=v+2 := by unfold a;omega
  have kl : k+1 ≤ l := by unfold l;omega
  have ki : k ≤ i := Nat.le_add_left _ _
  obtain ⟨t,atv,eq,cov⟩ := ladder i a (2^i) (by omega)
  let d := l+(t+1)
  have kd : k ≤ d := by unfold d;omega
  have phase : d ≡ 2 [MOD 2^k] := by
    have m : d ≡ l+(a+1) [MOD 2^k] :=
      ((eq.add_right 1).add_left l).of_dvd (Nat.pow_dvd_pow _ ki)
    rw [aeq] at m
    have vd : 2^k ∣ v := (Nat.pow_dvd_pow 2 ki).trans (Nat.dvd_mul_right _ _)
    exact m.trans (by simpa only [zero_add] using vd.modEq_zero_nat.add_right 2)
  refine ⟨d,kd,phase,?_⟩
  intro n nd al s sn z
  have ne : n%2=0 := by
    have r : d ≡ 2 [MOD 2^1] := phase.of_dvd (Nat.pow_dvd_pow _ (by omega))
    have p : 2^1 ∣ n+d := (Nat.pow_dvd_pow 2 (by omega : 1 ≤ d)).trans al
    simp only [Nat.ModEq,pow_one] at r p
    omega
  let N := n+l
  have alg : 2^(t+1) ∣ N+(t+1) := by
    rw [show N+(t+1)=n+d by unfold N d;omega]
    exact (Nat.pow_dvd_pow _ (by unfold d;omega : t+1 ≤ d)).trans al
  let j := n-s+l
  have sj : s+j=N := by unfold j N;omega
  let y := rumorSeq 2 s z j
  have yl : y ≤ N := by
    unfold y
    obtain ⟨w,ew⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by unfold j;omega)
    rw [ew,rumorSeq]
    exact (Nat.mod_lt _ (by omega)).le.trans (by omega)
  obtain ⟨w,wl,ev⟩ := lift_low yl alg.choose_spec
  have lt : rumorSeq 2 N y (t+1) < t+1+N := by
    rw [rumorSeq];exact Nat.mod_lt _ (by omega)
  have allow := Nat.le_of_dvd (by omega : 0 < N+(t+1)) alg
  rw [pow_succ'] at allow
  have f := cov N alg w wl (by omega)
  let S := ((range (N+1)).filter fun u =>
    rumorSeq 2 N u t=rumorSeq 2 N w t).image (fun u => u%2^i)
  have full : S=range (2^i) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      obtain ⟨u,_,rfl⟩ := mem_image.mp hc
      exact mem_range.mpr (Nat.mod_lt _ (by positivity))
    rw [card_range]
    exact (by omega : 2^i ≤ min (2^i) (2^i+1)).trans f
  have want : 2^l%2^i ∈ S := by
    rw [full]
    exact mem_range.mpr (Nat.mod_lt _ (by positivity))
  obtain ⟨u,hu,eu⟩ := mem_image.mp want
  obtain ⟨ur,uv⟩ := mem_filter.mp hu
  have ul : u ≤ n+l := Nat.le_of_lt_succ (mem_range.mp ur)
  obtain ⟨x,xl,xm,xv⟩ := prescribe kl (by unfold d at nd;omega) ne
    (by unfold l;omega) ul eu
  refine ⟨x,xl,xm,?_⟩
  rw [show n-s+d=j+(t+1) by unfold j d;omega,
    ←OMA.R_oeis_a177356_R2.restart 2 s z,←OMA.R_oeis_a177356_R2.restart 2 n x,sj,xv]
  change rumorSeq 2 N u (t+1)=rumorSeq 2 N y (t+1)
  rw [rumorSeq,uv,ev,Nat.mod_eq_of_lt lt]

/-! ## Separating bounded visits from recurrence -/

theorem agree {s z n x d : ℕ} (sn : s < n)
    (eq : rumorSeq 2 n x d=rumorSeq 2 s z (n-s+d)) (t : ℕ) (dt : d ≤ t) :
    rumorSeq 2 n x t=rumorSeq 2 s z (n-s+t) := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le dt
  rw [←add_assoc,←OMA.R_oeis_a177356_R2.restart 2 n x,←OMA.R_oeis_a177356_R2.restart 2 s z,eq,
    show s+(n-s+d)=n+d by omega]

theorem eventually_ne (h : H2) (s z r : ℕ) (rp : 0 < r) :
    ∃ T : ℕ, ∀ t ≥ T, rumorSeq 2 s z t ≠ r := by
  obtain ⟨k,hk,test⟩ := h r rp
  obtain ⟨d,kd,ph,hit⟩ := steer k hk
  obtain ⟨n,hn,al,avoid⟩ := test d kd ph (s+d)
  have sn : s < n := by omega
  obtain ⟨x,xl,xm,eq⟩ := hit n (by omega) al s sn z
  obtain ⟨T,late⟩ := avoid x xl xm
  refine ⟨n+d+T,?_⟩
  intro t ht
  have e := agree sn eq (t-(n-s)) (by omega)
  rw [Nat.add_sub_of_le (by omega : n-s ≤ t)] at e
  rw [←e]
  exact late _ (by omega)

theorem escape (h : H2) {s z : ℕ} (survives : ∀ t, rumorSeq 2 s z t ≠ 0)
    (B : ℕ) : ∃ T : ℕ, ∀ t ≥ T, B < rumorSeq 2 s z t := by
  induction B with
  | zero => exact ⟨0,fun t _ => Nat.pos_of_ne_zero (survives t)⟩
  | succ B ih =>
    obtain ⟨T,ht⟩ := ih
    obtain ⟨U,hu⟩ := eventually_ne h s z (B+1) (by omega)
    refine ⟨T+U,?_⟩
    intro t l
    have := ht t (by omega)
    have := hu t (by omega)
    omega

theorem growth (n x t : ℕ) : rumorSeq 2 n x t ≤ 2^t*x := by
  induction t with
  | zero => simp [rumorSeq]
  | succ t ih =>
    rw [rumorSeq,pow_succ',mul_assoc]
    exact (Nat.mod_le _ _).trans (Nat.mul_le_mul_left 2 ih)

/-- A bounded visit can be moved past the meeting time at bounded cost. -/
theorem bounded_after {n x d B : ℕ} (small : ∃ t, rumorSeq 2 n x t ≤ B) :
    ∃ t ≥ d, rumorSeq 2 n x t ≤ 2^d*B := by
  obtain ⟨t,le⟩ := small
  refine ⟨t+d,by omega,?_⟩
  rw [←OMA.R_oeis_a177356_R2.restart]
  exact (growth _ _ _).trans (Nat.mul_le_mul_left _ le)

theorem binary (h₁ : H1) (h₂ : H2) (s z : ℕ) :
    ∃ t, rumorSeq 2 s z t=0 := by
  by_contra neg
  have live : ∀ t, rumorSeq 2 s z t ≠ 0 := fun t e => neg ⟨t,e⟩
  obtain ⟨k,hk,test⟩ := h₁
  obtain ⟨d,kd,ph,hit⟩ := steer k hk
  obtain ⟨B,good⟩ := test d kd ph
  obtain ⟨T,large⟩ := escape h₂ live (2^d*B)
  obtain ⟨n,hn,al,visit⟩ := good (s+d+T)
  have sn : s < n := by omega
  obtain ⟨x,xl,xm,eq⟩ := hit n (by omega) al s sn z
  obtain ⟨t,dt,le⟩ := bounded_after (d:=d) (visit x xl xm)
  rw [agree sn eq _ dt] at le
  exact (large _ (by omega : T ≤ n-s+t)).not_ge le

theorem main : H1 → H2 → OMA.R_oeis_a177356_R2.H1 := by
  intro h₁ h₂ n z _ _ _ _ _ _
  exact binary h₁ h₂ n z

end OMA.R_oeis_a177356_R2_H1_R2
