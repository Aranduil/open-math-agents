import OMAReductions.R_mo_487119_R2_H2_R2_H1_R1

-- Reduction mo-487119.R2.H2.R2.H1.R1.H1.R1 of step mo-487119.R2.H2.R2.H1.R1.H1
-- Credit: @PythonProgrammer77

namespace OMA.R_mo_487119_R2_H2_R2_H1_R1_H1_R1

/-!
Extend Ho2ru's small-denominator test (notes on MO 487119)
to arbitrary positive numerators, denominators and error bounds.
I use the drift from TheBeems and the modular lemmas of Falcury.

View d j + 2*j as the current coordinate. Away from odd multiples
of p and q it rises by two. Seeing an odd multiple x of g, where
g is p or q, it jumps to x+g. The relative order of these markers
and endpoints is what has to be preserved over successive blocks.
-/

open OMA.R_mo_487119_R2_H2_R2_H1_R1

variable {n L R : ℕ} {d : ℕ → ℕ}

private lemma slide (hn : 5 ≤ n)
    (step : ∀ j < n-1, d (j+1) + 1 = d j + Nat.gcd n (d j + 2*j + 1))
    (i y : ℕ) (lo : d i + 2*i ≤ y) (hi : y ≤ n)
    (ei : (d i + 2*i)%2 = 0) (ey : y%2 = 0)
    (free : ∀ z, d i + 2*i < z → z ≤ y → z%2 = 1 → Nat.gcd n z = 1) :
    ∃ l, d l + 2*l = y ∧ d l = d i := by
  obtain ⟨t, ht⟩ : ∃ t, y = d i + 2*i + 2*t := ⟨(y-(d i+2*i))/2, by omega⟩
  have h (k : ℕ) (hk : k ≤ t) : d (i+k) = d i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have u := ih (by omega)
      have b := step (i+k) (by omega)
      rw [free _ (by omega) (by omega) (by omega)] at b
      rw [← Nat.add_assoc]
      omega
  exact ⟨i+t, by rw [h t le_rfl]; omega, h t le_rfl⟩

/-- T r places the markers of one block in block number r.
The drift accumulated from any endpoint to the end depends only
on the endpoint label, even when the distances change. -/
private lemma replay (hn : 5 ≤ n)
    (step : ∀ j < n-1, d (j+1) + 1 = d j + Nat.gcd n (d j + 2*j + 1))
    (T : ℕ → ℕ → ℕ)
    (bound : ∀ r < R, (r+1)*L ≤ n)
    (endEven : ∀ r, ((r+1)*L)%2 = 0)
    (place : ∀ r < R, ∀ x ≤ L, Nat.gcd n x ≠ 1 →
      r*L ≤ T r x ∧ T r x ≤ (r+1)*L ∧ T r x % 2 = x % 2)
    (order : ∀ r < R, ∀ x ≤ L, Nat.gcd n x ≠ 1 →
      ∀ y ≤ L, Nat.gcd n y ≠ 1 → (T r x < T r y ↔ x < y))
    (jump : ∀ r < R, ∀ x ≤ L, Nat.gcd n x ≠ 1 → x%2 = 1 →
      let g := Nat.gcd n x
      Nat.gcd n (T r x) = g ∧ x+g ≤ L ∧ (x+g)%2 = 0 ∧
      Nat.gcd n (x+g) ≠ 1 ∧ T r (x+g) = T r x + g)
    (onto : ∀ r < R, ∀ z, r*L < z → z ≤ (r+1)*L → z%2 = 1 → Nat.gcd n z ≠ 1 →
      ∃ x ≤ L, Nat.gcd n x ≠ 1 ∧ x%2 = 1 ∧ T r x = z) :
    ∀ s ≤ L, Nat.gcd n s ≠ 1 → s%2 = 0 →
      ∃ D, (s = 0 → (∃ x ≤ L, Nat.gcd n x ≠ 1 ∧ x%2 = 1) → 0 < D) ∧
        ∀ r < R, ∀ i, d i + 2*i = T r s →
          ∃ l, d l + 2*l = (r+1)*L ∧ d l = d i + D := by
  classical
  intro s
  induction hs : L-s using Nat.strong_induction_on generalizing s with
  | h m ih =>
    intro sl gs es
    have clear (r : ℕ) (hr : r < R) (i : ℕ) (h : d i + 2*i = T r s)
        (y : ℕ) (hy : y ≤ (r+1)*L)
        (none : ∀ x ≤ L, s < x → Nat.gcd n x ≠ 1 → x%2 = 1 → y < T r x) :
        ∀ z, d i + 2*i < z → z ≤ y → z%2 = 1 → Nat.gcd n z = 1 := by
      intro z lo hi oz
      by_contra bad
      obtain ⟨x,hx,gx,ox,hz⟩ := onto r hr z
        (lt_of_le_of_lt (place r hr s sl gs).1 (by omega)) (hi.trans hy) oz bad
      have sx := (order r hr s sl gs x hx gx).mp (by omega)
      have := none x hx sx gx ox
      omega
    by_cases ex : ∃ x ≤ L, s < x ∧ Nat.gcd n x ≠ 1 ∧ x%2 = 1
    · let x := Nat.find ex
      obtain ⟨xl, sx, gx, ox⟩ : x ≤ L ∧ s < x ∧ Nat.gcd n x ≠ 1 ∧ x%2 = 1 := Nat.find_spec ex
      let g := Nat.gcd n x
      have pos : 1 < g := by
        have : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
        change g ≠ 1 at gx
        omega
      by_cases rp : 0 < R
      · obtain ⟨_, le, ee, gg, _⟩ := jump 0 rp x xl gx ox
        change x+g ≤ L at le
        obtain ⟨D, _, tail⟩ := ih (L-(x+g)) (by omega) (x+g) rfl le gg ee
        refine ⟨g-1+D, by intros; omega, ?_⟩
        intro r hr i hi
        have htx := (order r hr s sl gs x xl gx).mpr sx
        have ⟨_, bx, tx⟩ := place r hr x xl gx
        have amin (z : ℕ) (zl : z ≤ L) (sz : s < z) (gz : Nat.gcd n z ≠ 1) (oz : z%2 = 1) :
            T r x - 1 < T r z := by
          have xz : x ≤ z := Nat.find_min' ex ⟨zl,sz,gz,oz⟩
          rcases xz.eq_or_lt with e | e
          · rw [e] at htx ⊢
            omega
          · have := (order r hr x xl gx z zl gz).mpr e
            omega
        have ts := (place r hr s sl gs).2.2
        obtain ⟨j, hj, dj⟩ := slide hn step i (T r x-1) (by omega) (by have := bound r hr; omega)
          (by omega) (by omega) (clear r hr i hi _ (by omega) amin)
        have sj := step j (by have := bound r hr; omega)
        obtain ⟨gr, _, _, _, endpt⟩ := jump r hr x xl gx ox
        rw [show d j + 2*j + 1 = T r x by omega, gr] at sj
        change d (j+1) + 1 = d j + g at sj
        obtain ⟨l,el,dl⟩ := tail r hr (j+1) (by rw [endpt]; change _ = T r x + g; omega)
        exact ⟨l, el, by omega⟩
      · exact ⟨1, by intros; omega, by intro r hr; omega⟩
    · refine ⟨0, ?_, ?_⟩
      · rintro rfl ⟨x,xl,gx,ox⟩
        exact False.elim (ex ⟨x,xl,by omega,gx,ox⟩)
      intro r hr i hi
      have ⟨_, b, e⟩ := place r hr s sl gs
      exact slide hn step i ((r+1)*L) (by omega) (bound r hr) (by omega) (endEven r)
        (clear r hr i hi _ le_rfl (fun x xl sx gx ox => False.elim (ex ⟨x,xl,sx,gx,ox⟩)))

/-- R long tested intervals with equal positive increments force
a whole primorial into one increment. -/
private lemma charge (hn : 5 ≤ n) (hr : 0 < R)
    (start : d 0 = 0)
    (step : ∀ j < n-1, d (j+1) + 1 = d j + Nat.gcd n (d j + 2*j + 1))
    (guard : ∀ j < n-1, Nat.gcd (2*n + d j - 1) (2*j+1) = 1)
    (top : R*L ≤ n) (size : 2*R ≤ L) (evenL : L%2 = 0)
    (quiet : ∀ r < R, ∀ z, r*L < z → z ≤ r*L+2*R → Nat.gcd n z = 1)
    (D : ℕ) (pos : 0 < D)
    (stride : ∀ r < R, ∀ i, d i + 2*i = r*L →
          ∃ l, d l + 2*l = (r+1)*L ∧ d l = d i + D) :
    primorial R ≤ L := by
  have hD : D ≤ L ∧ D%2 = 0 := by
    obtain ⟨l, el, dl⟩ := stride 0 hr 0 (by simp [start])
    simp only [zero_add, one_mul, start] at el dl
    omega
  have cum (r : ℕ) (le : r ≤ R) : ∃ i, d i+2*i = r*L ∧ d i = r*D := by
    induction r with
    | zero => exact ⟨0,by simp [start],by simp [start]⟩
    | succ r ih =>
      obtain ⟨i,hi,di⟩ := ih (by omega)
      obtain ⟨j,hj,dj⟩ := stride r le i hi
      exact ⟨j,hj, by rw [dj,di,Nat.succ_mul]⟩
  by_contra! bad
  obtain ⟨v, pv, v3, vr, nd⟩ := missing (p:=D+1) (by omega) (by omega)
    (show D+1 ≤ primorial R by omega)
  rw [Nat.add_sub_cancel] at nd
  obtain ⟨r, rv, dv⟩ := align pv nd (2*n-1)
  obtain ⟨i, hi, di⟩ := cum r (by omega)
  obtain ⟨j, jv, jdiv⟩ := align pv (u:=2) (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega) (2*i+1)
  have rr : r < R := by omega
  have cap : r*L + 2*R ≤ n := by
    have h := (Nat.mul_le_mul_right L rr).trans top
    rw [Nat.succ_mul] at h
    omega
  have even : (r*L)%2 = 0 := by rw [Nat.mul_mod,evenL]; simp
  obtain ⟨l,hl,eq⟩ := slide hn step i (r*L+2*j) (by omega) (by omega) (by omega)
    (by omega) (fun z a b _ => quiet r rr z (by omega) (by omega))
  have gg := guard l (by omega)
  have g : v ∣ Nat.gcd (2*n + d l - 1) (2*l+1) := Nat.dvd_gcd
    (by rw [show 2*n + d l - 1 = 2*n-1+r*D by omega]; exact dv)
    (by rw [show 2*l+1 = 2*i+1+j*2 by omega]; exact jdiv)
  rw [gg] at g
  exact pv.not_dvd_one g

variable {p q a b E : ℕ}

/-- In a cross comparison the sign can be read using the reference
ratio a/b, resolving exact ties in the direction of the error. -/
private lemma cross (hb : 0 < b) (u v : ℕ) (vp : 0 < v)
    (err : a*p ≤ b*q+E) (err' : b*q ≤ a*p+E) (sm : v*E < p) :
    (u*p < v*q ↔ u*b < v*a ∨ (u*b = v*a ∧ a*p < b*q)) := by
  have h1 : (v*a)*p ≤ (v*q)*b + v*E := by
    calc
      _ = v*(a*p) := by ring
      _ ≤ v*(b*q+E) := Nat.mul_le_mul_left v err
      _ = _ := by ring
  have h2 : (v*q)*b ≤ (v*a)*p + v*E := by
    calc
      _ = v*(b*q) := by ring
      _ ≤ v*(a*p+E) := Nat.mul_le_mul_left v err'
      _ = _ := by ring
  rw [← Nat.mul_lt_mul_right hb, show u*p*b = (u*b)*p by ring]
  rcases lt_trichotomy (u*b) (v*a) with h | h | h
  · have hh := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at hh
    omega
  · rw [h, lt_self_iff_false, false_or, and_iff_right rfl,
      mul_assoc v a p, show v*q*b = v*(b*q) by ring, Nat.mul_lt_mul_left vp]
  · have hh := Nat.mul_le_mul_right p h
    rw [Nat.succ_mul] at hh
    omega

private lemma ordered (hb : 0 < b) (err : a*p ≤ b*q+E) (err' : b*q ≤ a*p+E)
    (sm : 2*b*R*E < p) (r : ℕ) (hr : r < R) (u v : ℕ) (vp : 0 < v) (vb : v ≤ 2*b) :
    (u*p + r*(2*a*p) < v*q + r*(2*b*q) ↔ u*p < v*q) := by
  have s (t : ℕ) (ht : t ≤ 2*b*R) : t*E < p :=
    (Nat.mul_le_mul_right E ht).trans_lt sm
  have bb : v + r*(2*b) ≤ 2*b*R := by
    have h := Nat.mul_le_mul_left (2*b) hr
    rw [Nat.mul_succ, Nat.mul_comm (2*b) r] at h
    omega
  rw [show u*p+r*(2*a*p) = (u+r*(2*a))*p by ring,
    show v*q+r*(2*b*q) = (v+r*(2*b))*q by ring,
    cross hb _ _ (by omega) err err' (s _ bb), cross hb _ _ vp err err' (s _ (by omega)),
    add_mul,add_mul,show r*(2*a)*b = r*(2*b)*a by ring]
  omega

private lemma factors (pp : p.Prime) (qp : q.Prime) (pq : p < q)
    {x : ℕ} (pos : 0 < x) (small : x < p*q) (bad : Nat.gcd (p*q) x ≠ 1) :
    Nat.gcd (p*q) x = p ∨ Nat.gcd (p*q) x = q := by
  have h : ¬ (p ∣ x ∧ q ∣ x) := by
    rintro ⟨a,b⟩
    exact (not_le.mpr small) (Nat.le_of_dvd pos
      (((Nat.coprime_primes pp qp).mpr pq.ne).mul_dvd_of_dvd_of_dvd a b))
  by_cases hp : p ∣ x
  · left
    rw [(qp.coprime_iff_not_dvd.mpr (fun hq => h ⟨hp,hq⟩)).gcd_mul_right_cancel p,
      Nat.gcd_eq_left hp]
  have cop := pp.coprime_iff_not_dvd.mpr hp
  by_cases hq : q ∣ x
  · right
    rw [cop.gcd_mul_left_cancel q, Nat.gcd_eq_left hq]
  exact False.elim (bad (Nat.coprime_mul_iff_left.mpr
    ⟨cop,qp.coprime_iff_not_dvd.mpr hq⟩).gcd_eq_one)

private lemma recover (pp : p.Prime) (qp : q.Prime) (pq : p < q)
    {g x : ℕ} (hg : g = p ∨ g = q) (pos : 0 < x) (small : x < p*q) (dvd : g ∣ x) :
    Nat.gcd (p*q) x = g := by
  have dg : g ∣ Nat.gcd (p*q) x :=
    Nat.dvd_gcd (by rcases hg with rfl|rfl <;> simp) dvd
  have pr : g.Prime := by rcases hg with rfl|rfl <;> assumption
  have h := factors pp qp pq pos small (fun e => pr.not_dvd_one (e ▸ dg : g ∣ 1))
  have pg : (Nat.gcd (p*q) x).Prime := by rcases h with e|e <;> rw [e] <;> assumption
  exact ((Nat.prime_dvd_prime_iff_eq pr pg).mp dg).symm

/-- Each block extends to the later of its two even endpoints.
The discrepancy between the endpoints is shorter than a step on
either grid, leaving a quiet interval at the start of every block. -/
private lemma transport (pp : p.Prime) (qp : q.Prime) (pq : p < q)
    (p5 : 5 ≤ p) (hr : 0 < R) (pl : p ≤ L) (el : L%2 = 0) (top : R*L < p*q)
    (B : ℕ → ℕ)
    (span : ∀ g, g = p ∨ g = q → g ∣ B g ∧ B g % 2 = 0 ∧ B g ≤ L ∧
        R*L + 2*R < R*B g + g)
    (cmp : ∀ r < R, ∀ x y, 0 < x → 0 < y → p ∣ x → q ∣ y → y ≤ B q →
        (x+r*B p < y+r*B q ↔ x < y))
    (start : d 0 = 0)
    (step : ∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1))
    (guard : ∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1) :
    primorial R ≤ L := by
  have pL : L < p*q := lt_of_le_of_lt (Nat.le_mul_of_pos_left L hr) top
  have hn : 5 ≤ p*q := by omega
  have cap (r : ℕ) (le : r ≤ R) : r*L < p*q := (Nat.mul_le_mul_right L le).trans_lt top
  have gap (g : ℕ) (hg : g = p ∨ g = q) (r : ℕ) (le : r ≤ R) :
      r*L + 2*R < r*B g + g := by
    have ⟨_,_,b,h⟩ := span g hg
    have c := Nat.mul_le_mul_right (L-B g) le
    rw [Nat.mul_sub, Nat.mul_sub] at c
    have := Nat.mul_le_mul_left R b
    omega
  have edge (g : ℕ) (hg : g = p ∨ g = q) (r : ℕ) (le : r ≤ R)
      (x : ℕ) (xl : x ≤ r*L) (gx : g ∣ x) : x ≤ r*B g := by
    by_contra! h
    have dv := Nat.dvd_sub gx (dvd_mul_of_dvd_right (span g hg).1 r)
    have := Nat.le_of_dvd (by omega : 0 < x-r*B g) dv
    have := gap g hg r le
    omega
  have localEdge (x : ℕ) (xl : x ≤ L) (ne : Nat.gcd (p*q) x ≠ 1) : x ≤ B (Nat.gcd (p*q) x) := by
    by_cases xp : 0 < x
    · simpa using edge _ (factors pp qp pq xp (by omega) ne) 1 hr x (by simpa) (Nat.gcd_dvd_right _ _)
    · omega
  let T := fun r x : ℕ => if x = 0 then r*L else x + r*B (Nat.gcd (p*q) x)
  have bound (r : ℕ) (lt : r < R) : (r+1)*L ≤ p*q := (cap _ lt).le
  have props (r : ℕ) (lt : r < R) (x : ℕ) (xl : x ≤ L)
      (nx : Nat.gcd (p*q) x ≠ 1) (xp : 0 < x) :
      r*L < T r x ∧ T r x ≤ (r+1)*L ∧ T r x % 2 = x % 2 ∧
      Nat.gcd (p*q) (T r x) = Nat.gcd (p*q) x := by
    let g := Nat.gcd (p*q) x
    have hg : g = p ∨ g = q := factors pp qp pq xp (by omega) nx
    obtain ⟨bg,eb,bl,_⟩ := span g hg
    have dv : g ∣ x := Nat.gcd_dvd_right _ _
    have px := Nat.le_of_dvd xp dv
    have gl := gap g hg r lt.le
    have ev : (r*B g)%2 = 0 := by rw [Nat.mul_mod,eb]; simp
    have te : T r x = x + r*B g := if_neg xp.ne'
    have tl : T r x ≤ (r+1)*L := by
      have := Nat.mul_le_mul_left r bl
      rw [Nat.succ_mul]
      omega
    refine ⟨by omega,tl,by omega,recover pp qp pq hg (by omega)
      (lt_of_le_of_lt tl (cap _ lt)) ?_⟩
    rw [te]
    exact dvd_add dv (dvd_mul_of_dvd_right bg r)
  have orderedHere (r : ℕ) (lt : r < R) (x : ℕ) (xl : x ≤ L)
      (nx : Nat.gcd (p*q) x ≠ 1) (y : ℕ) (yl : y ≤ L)
      (ny : Nat.gcd (p*q) y ≠ 1) : T r x < T r y ↔ x < y := by
    by_cases x0 : x = 0
    · by_cases y0 : y = 0
      · simp [x0,y0]
      have := (props r lt y yl ny (by omega)).1
      rw [x0,show T r 0 = r*L from if_pos rfl]
      omega
    have ⟨tx,_,_,gx⟩ := props r lt x xl nx (by omega)
    by_cases y0 : y = 0
    · rw [y0,show T r 0 = r*L from if_pos rfl]
      omega
    have gy := (props r lt y yl ny (by omega)).2.2.2
    have X := localEdge x xl nx
    have Y := localEdge y yl ny
    have hx := Nat.gcd_dvd_right (p*q) x
    have hy := Nat.gcd_dvd_right (p*q) y
    have tx' : T r x = x+r*B (Nat.gcd (p*q) x) := if_neg x0
    have ty' : T r y = y+r*B (Nat.gcd (p*q) y) := if_neg y0
    rcases factors pp qp pq (by omega : 0 < x) (by omega) nx with px|px <;>
      rcases factors pp qp pq (by omega : 0 < y) (by omega) ny with py|py <;>
      rw [px] at hx tx' gx X <;> rw [py] at hy ty' gy Y
    · omega
    · rw [tx',ty']
      exact cmp r lt x y (by omega) (by omega) hx hy Y
    · have ne : T r x ≠ T r y := by intro h; rw [h,gy] at gx; omega
      have ne' : x ≠ y := by intro h; rw [h,py] at px; omega
      have := cmp r lt y x (by omega) (by omega) hy hx X
      omega
    · omega
  have ends (r : ℕ) : ((r+1)*L)%2 = 0 := by rw [Nat.mul_mod,el]; simp
  have place (r : ℕ) (lt : r < R) (x : ℕ) (xl : x ≤ L) (nx : Nat.gcd (p*q) x ≠ 1) :
      r*L ≤ T r x ∧ T r x ≤ (r+1)*L ∧ T r x % 2 = x % 2 := by
    by_cases x0 : x = 0
    · have ev : (r*L)%2 = 0 := by rw [Nat.mul_mod,el]; simp
      rw [x0, show T r 0 = r*L from if_pos rfl,Nat.succ_mul]
      omega
    obtain ⟨a1,a2,a3,_⟩ := props r lt x xl nx (by omega)
    exact ⟨a1.le,a2,a3⟩
  have jump (r : ℕ) (lt : r < R) (x : ℕ) (xl : x ≤ L) (nx : Nat.gcd (p*q) x ≠ 1)
      (ox : x%2 = 1) :
      let g := Nat.gcd (p*q) x
      Nat.gcd (p*q) (T r x) = g ∧ x+g ≤ L ∧ (x+g)%2 = 0 ∧
      Nat.gcd (p*q) (x+g) ≠ 1 ∧ T r (x+g) = T r x + g := by
    let g := Nat.gcd (p*q) x
    have hg : g = p ∨ g = q := factors pp qp pq (by omega) (by omega) nx
    have pg : g.Prime := by rcases hg with h|h <;> rw [h] <;> assumption
    have og := Nat.odd_iff.mp (pg.odd_of_ne_two (by omega))
    have ⟨dv,ev,bl,_⟩ := span g hg
    have gx : g ∣ x := Nat.gcd_dvd_right _ _
    have xb : x ≤ B g := localEdge x xl nx
    have extra := Nat.le_of_dvd (by omega : 0 < B g - x) (Nat.dvd_sub dv gx)
    have g' := recover pp qp pq hg (by omega : 0 < x+g) (by omega) (dvd_add gx dvd_rfl)
    refine ⟨(props r lt x xl nx (by omega)).2.2.2,by omega,by omega,by rw [g']; exact nx,?_⟩
    change T r (x+g) = T r x + g
    simp only [T,if_neg (by omega : x+g ≠ 0), if_neg (by omega : x ≠ 0),g']
    change x + g + r * B g = x + r * B g + g
    omega
  have onto (r : ℕ) (lt : r < R) (z : ℕ) (zl : r*L < z) (zu : z ≤ (r+1)*L)
      (oz : z%2 = 1) (nz : Nat.gcd (p*q) z ≠ 1) :
      ∃ x ≤ L, Nat.gcd (p*q) x ≠ 1 ∧ x%2 = 1 ∧ T r x = z := by
    let g := Nat.gcd (p*q) z
    have hg : g = p ∨ g = q := factors pp qp pq (by omega) (zu.trans_lt (cap _ lt)) nz
    have ⟨dv,ev,bl,_⟩ := span g hg
    have gz : g ∣ z := Nat.gcd_dvd_right _ _
    have zz := edge g hg (r+1) lt z zu gz
    rw [Nat.succ_mul] at zz
    have eb : (r*B g)%2 = 0 := by rw [Nat.mul_mod,ev]; simp
    have := Nat.mul_le_mul_left r bl
    let x := z-r*B g
    have xp : 0 < x := by unfold x; omega
    have xl : x ≤ L := by unfold x; omega
    have ss : z = x+r*B g := by unfold x; omega
    have g' := recover pp qp pq hg xp (by omega) (Nat.dvd_sub gz (dvd_mul_of_dvd_right dv r))
    change Nat.gcd (p*q) x = g at g'
    change g ≠ 1 at nz
    refine ⟨x,xl,by omega,by omega,?_⟩
    simp only [T,if_neg xp.ne',g']
    exact ss.symm
  have g0 : Nat.gcd (p*q) 0 ≠ 1 := by rw [Nat.gcd_zero_right]; omega
  obtain ⟨D,pos,stride⟩ := replay hn step T bound ends place orderedHere jump onto
    0 (Nat.zero_le _) g0 rfl
  have gp : Nat.gcd (p*q) p ≠ 1 := by rw [Nat.gcd_eq_right (dvd_mul_right p q)]; omega
  have hd := pos rfl ⟨p,pl,gp,Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))⟩
  have len : 2*R ≤ L := by
    have h := gap p (Or.inl rfl) 0 (by omega)
    simp only [zero_mul] at h
    omega
  refine charge hn hr start step guard top.le len el ?_ D hd ?_
  · intro r lt z zl zu
    by_contra nz
    have capz : z ≤ (r+1)*L := by rw [Nat.succ_mul]; omega
    let g := Nat.gcd (p*q) z
    have hg : g = p ∨ g = q := factors pp qp pq (by omega) (capz.trans_lt (cap _ lt)) nz
    have ⟨dv,_,bl,_⟩ := span g hg
    have bd := Nat.mul_le_mul_left r bl
    have low := Nat.le_of_dvd (by omega : 0 < z - r*B g)
      (Nat.dvd_sub (Nat.gcd_dvd_right (p*q) z) (dvd_mul_of_dvd_right dv r))
    have := gap g hg r lt.le
    change g ≤ z - r*B g at low
    omega
  · simpa only [T,if_pos rfl] using stride

/-- A uniform separation theorem. If a/b approximates q/p
with error at most E/(bp), the later of the two endpoints of
a block is at least the product of all primes up to R. -/
theorem separation (pp : p.Prime) (qp : q.Prime) (pq : p < q) (p5 : 5 ≤ p)
    (start : d 0 = 0)
    (step : ∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1))
    (guard : ∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < R)
    (err : a*p ≤ b*q+E) (err' : b*q ≤ a*p+E)
    (sm : 2*b*R*E < p) (quiet : 2*R*E+2*R < p)
    (top : R * max (2*a*p) (2*b*q) < p*q) :
    primorial R ≤ max (2*a*p) (2*b*q) := by
  let L := max (2*a*p) (2*b*q)
  let B := fun g : ℕ => if g = p then 2*a*p else 2*b*q
  have bp : B p = 2*a*p := if_pos rfl
  have bq : B q = 2*b*q := if_neg pq.ne'
  have ep : (2*a*p)%2 = 0 := by rw [mul_assoc]; omega
  have eq : (2*b*q)%2 = 0 := by rw [mul_assoc]; omega
  have pl : p ≤ L := le_trans (Nat.le_mul_of_pos_left p (show 0 < 2*a by omega)) (le_max_left _ _)
  have el : L%2 = 0 := by unfold L; omega
  apply transport pp qp pq p5 hr pl el top B _ _ start step guard
  · intro g hg
    have x : L ≤ B g + 2*E := by
      rcases hg with rfl|rfl
      · rw [bp]; unfold L; rw [mul_assoc 2, mul_assoc 2 b]; omega
      · rw [bq]; unfold L; rw [mul_assoc 2, mul_assoc 2 b]; omega
    have y := Nat.mul_le_mul_left R x
    rw [Nat.mul_add,show R*(2*E) = 2*R*E by ring] at y
    rcases hg with e|e
    · rw [e,bp] at y ⊢
      exact ⟨dvd_mul_left _ _,ep,le_max_left _ _,by omega⟩
    · rw [e,bq] at y ⊢
      exact ⟨dvd_mul_left _ _,eq,le_max_right _ _,by omega⟩
  · rintro r lt x y xp yp ⟨u,rfl⟩ ⟨v,rfl⟩ le
    rw [bq, Nat.mul_comm (2*b) q] at le
    have vpos : 0 < v := by by_contra! h; simp [show v = 0 by omega] at yp
    have vb := Nat.le_of_mul_le_mul_left le qp.pos
    rw [bp,bq,Nat.mul_comm p u,Nat.mul_comm q v]
    exact ordered hb err err' sm r lt u v vpos vb

/-- A surviving ratio must be separated from every rational.
The conclusion remains true with any positive R for which the
primorial reaches pq in place of the logarithmic cutoff. -/
theorem uniformGap (pp : p.Prime) (qp : q.Prime) (pq : p < q) (p5 : 5 ≤ p)
    (start : d 0 = 0)
    (step : ∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1))
    (guard : ∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1)
    (hr : 0 < R) (pr : p*q ≤ primorial R)
    (ha : 0 < a) (hb : 0 < b) :
    p ≤ 2*R*b*(Nat.dist (a*p) (b*q)+1) := by
  let e := Nat.dist (a*p) (b*q)
  have errs : a*p ≤ b*q+e ∧ b*q ≤ a*p+e := by
    unfold e
    rcases le_total (a*p) (b*q) with h | h
    · rw [Nat.dist_eq_sub_of_le h]; omega
    · rw [Nat.dist_eq_sub_of_le_right h]; omega
  by_contra! bad
  change 2*R*b*(e+1) < p at bad
  have sm : 2*b*R*e < p := by
    rw [show 2*b*R = 2*R*b by ring]
    rw [Nat.mul_succ] at bad
    omega
  have quiet : 2*R*e+2*R < p := by
    rw [← Nat.mul_succ]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hb)) bad
  have small : 2*R*b < p := by rw [Nat.mul_succ] at bad; omega
  have hi : R*(2*b*q) + q ≤ p*q := by
    rw [show R*(2*b*q)+q = (2*R*b+1)*q by ring]
    exact Nat.mul_le_mul_right _ small
  have top : R * max (2*a*p) (2*b*q) < p*q := by
    have z := Nat.mul_le_mul_left (2*R) errs.1
    rw [mul_add,show 2*R*(a*p) = R*(2*a*p) by ring,
      show 2*R*(b*q) = R*(2*b*q) by ring] at z
    rcases le_total (2*a*p) (2*b*q) with h|h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have low := separation pp qp pq p5 start step guard ha hb hr errs.1 errs.2 sm quiet top
  exact (not_le.mpr top) (pr.trans (low.trans (Nat.le_mul_of_pos_left _ hr)))

private lemma cut (p q : ℕ) (p5 : 5 ≤ p) (pq : p < q) :
    let R := ⌈3 * Real.log ((p*q:ℕ):ℝ)⌉₊
    0 < R ∧ p*q ≤ primorial R := by
  let R := ⌈3 * Real.log ((p*q:ℕ):ℝ)⌉₊
  have above : 3 * Real.log ((p*q:ℕ):ℝ) ≤ (R:ℝ) := Nat.le_ceil _
  have h5 : 5 ≤ R := by
    have hh := Real.log_le_log (by norm_num : (0:ℝ) < 2^3)
      (show (2:ℝ)^3 ≤ ((p*q:ℕ):ℝ) by norm_num; exact_mod_cast (show 8 ≤ p*q by nlinarith))
    rw [Real.log_pow] at hh
    norm_num at hh; rw [← Nat.cast_mul] at hh
    have : (5:ℝ) ≤ (R:ℝ) := by linarith [Real.log_two_gt_d9]
    exact_mod_cast this
  have hp : 0 < p*q := by nlinarith
  have ht := primorialBound h5
  have high : Real.log ((p*q:ℕ):ℝ) ≤ Real.log (primorial R) := by linarith
  have hpr : 0 < primorial R := primorial_pos _
  have hle := (Real.log_le_log_iff (by positivity : (0:ℝ) < ((p*q:ℕ):ℝ))
    (by positivity : (0:ℝ) < primorial R)).mp high
  exact ⟨show 0 < R by omega, by exact_mod_cast hle⟩

/-- Ratios between one and two. Only pairs passing the simultaneous separation tests remain. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 253 < p → p < q → p%3 = 1 → q%3 = 1 →
    q < 2*⌈3*Real.log p⌉₊*p →
    (∀ r : ℕ, r.Prime → 3 ≤ r → 2*r ≤ p+1 → ¬r ∣ p-1 →
      ∃ s b : ℕ, 2*b+1 ≤ p ∧ q ∣ 2*s*p+2*b+1 ∧ 2*s*p+2*b+1 < 2*(r-1)*p+2*r-1) →
    q < 2*p →
    (∀ a b : ℕ, 0 < a → 0 < b →
      p ≤ 2*⌈3 * Real.log ((p*q:ℕ):ℝ)⌉₊*b*(Nat.dist (a*p) (b*q)+1)) →
    ∀ d : ℕ → ℕ, d 0 = 0 →
      (∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1)) →
      (∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1) → False

/-- Ratios at least two. Only pairs passing the simultaneous separation tests remain. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 253 < p → p < q → p%3 = 1 → q%3 = 1 →
    q < 2*⌈3*Real.log p⌉₊*p →
    (∀ r : ℕ, r.Prime → 3 ≤ r → 2*r ≤ p+1 → ¬r ∣ p-1 →
      ∃ s b : ℕ, 2*b+1 ≤ p ∧ q ∣ 2*s*p+2*b+1 ∧ 2*s*p+2*b+1 < 2*(r-1)*p+2*r-1) →
    2*p ≤ q →
    (∀ a b : ℕ, 0 < a → 0 < b →
      p ≤ 2*⌈3 * Real.log ((p*q:ℕ):ℝ)⌉₊*b*(Nat.dist (a*p) (b*q)+1)) →
    ∀ d : ℕ → ℕ, d 0 = 0 →
      (∀ j < p*q-1, d (j+1) + 1 = d j + Nat.gcd (p*q) (d j + 2*j + 1)) →
      (∀ j < p*q-1, Nat.gcd (2*(p*q) + d j - 1) (2*j+1) = 1) → False

theorem main : H1 → H2 → OMA.R_mo_487119_R2_H2_R2_H1_R1.H1 := by
  intro near far p q pp qp p253 pq cp cq hlog early d start step guard
  have p5 : 5 ≤ p := by omega
  obtain ⟨hr, pr⟩ := cut p q p5 pq
  have tests := fun a b ha hb =>
    uniformGap (a:=a) (b:=b) pp qp pq p5 start step guard hr pr ha hb
  rcases lt_or_ge q (2*p) with h|h
  · exact near p q pp qp p253 pq cp cq hlog early h tests d start step guard
  · exact far p q pp qp p253 pq cp cq hlog early h tests d start step guard

end OMA.R_mo_487119_R2_H2_R2_H1_R1_H1_R1
