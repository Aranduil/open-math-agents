import OMAStatements.S_oeis_a381464_c2

/- The basic state lemmas, collision history and square ratio are adapted
from reductions/oeis-a381464.R2.lean (@MBimrose, building on R1).
Here we prove a uniform shift bound without a no-consecutive-products
hypothesis, and use freshness at the first conflict to order its edges. -/

namespace OMA.R_oeis_a381464_c2_R1

open OMA.S_oeis_a381464_c2

private lemma fill_other (v : ℕ → ℕ) {k x : ℕ} (hne : x ≠ k) :
    fill v k x = v x := by
  unfold fill
  split <;> simp [Function.update_of_ne hne]

private lemma fill_forced (v : ℕ → ℕ) {k : ℕ} (occupied : v k ≠ 0) :
    fill v k k = v k := by
  simp [fill, occupied]

private lemma fill_free (v : ℕ → ℕ) {k : ℕ}
    (tail : ∃ B, ∀ i ≥ B, v i = 0) (free : v k = 0) :
    ∃ t, 1 ≤ t ∧ v (k + t) = 0 ∧ fill v k k = k + t ∧
      ∀ s, 1 ≤ s → s < t → v (k + s) ≠ 0 := by
  obtain ⟨B, hB⟩ := tail
  let C : Set ℕ := {t | 1 ≤ t ∧ v (k + t) = 0}
  have ne : C.Nonempty := ⟨B + 1, by
    change 1 ≤ B + 1 ∧ v (k + (B + 1)) = 0
    exact ⟨by omega, hB _ (by omega)⟩⟩
  have inf_mem : 1 ≤ sInf C ∧ v (k + sInf C) = 0 := Nat.sInf_mem ne
  refine ⟨sInf C, inf_mem.1, inf_mem.2, by simp [fill, free, C], ?_⟩
  intro s pos small zero
  exact (not_le_of_gt small) (Nat.sInf_le (show s ∈ C from ⟨pos, zero⟩))

private lemma st_invariant (n : ℕ) :
    (∃ B, ∀ i ≥ B, st n i = 0) ∧
      ∀ i, 2 ≤ i → st n i ≠ 0 → i < st n i := by
  induction n with
  | zero =>
    refine ⟨⟨2, ?_⟩, ?_⟩
    · intro i hi
      simp [st, show i ≠ 1 by omega]
    · intro i hi hne
      exact (hne (by simp [st, show i ≠ 1 by omega])).elim
  | succ n ih =>
    have hk : n + 2 < fill (st n) (n + 2) (n + 2) := by
      by_cases free : st n (n + 2) = 0
      · obtain ⟨t, pos, _, value, _⟩ := fill_free (st n) ih.1 free
        rw [value]
        omega
      · rw [fill_forced (st n) free]
        exact ih.2 _ (by omega) free
    let y := fill (st n) (n + 2) (n + 2)
    change n + 2 < y at hk
    have hp : y < (n + 2) * y := by
      simpa only [one_mul] using
        (Nat.mul_lt_mul_of_pos_right (show 1 < n + 2 by omega) (show 0 < y by omega))
    obtain ⟨B, hB⟩ := ih.1
    refine ⟨⟨max B (y + 1), ?_⟩, ?_⟩
    · intro i hi
      have hib : B ≤ i := (le_max_left _ _).trans hi
      have hiy : y + 1 ≤ i := (le_max_right _ _).trans hi
      change Function.update (fill (st n) (n + 2)) y ((n + 2) * y) i = 0
      rw [Function.update_of_ne (show i ≠ y by omega), fill_other _ (show i ≠ n + 2 by omega)]
      exact hB i hib
    · intro i hi hne
      change Function.update (fill (st n) (n + 2)) y ((n + 2) * y) i ≠ 0 at hne
      change i < Function.update (fill (st n) (n + 2)) y ((n + 2) * y) i
      by_cases hiy : i = y
      · subst i
        simpa only [Function.update_self] using hp
      · rw [Function.update_of_ne hiy] at hne ⊢
        by_cases hik : i = n + 2
        · subst i
          exact hk
        · rw [fill_other _ hik] at hne ⊢
          exact ih.2 i hi hne

lemma choice_gt {k : ℕ} (hk : 2 ≤ k) : k < (fill (st (k - 2)) k k) := by
  by_cases free : st (k - 2) k = 0
  · obtain ⟨t, pos, _, value, _⟩ := fill_free _ (st_invariant _).1 free
    rw [value]
    omega
  · rw [fill_forced _ free]
    exact (st_invariant _).2 k hk free

lemma choice_free_spec {k : ℕ} (free : st (k - 2) k = 0) :
    ∃ t, 1 ≤ t ∧ st (k - 2) (k + t) = 0 ∧ (fill (st (k - 2)) k k) = k + t ∧
      ∀ s, 1 ≤ s → s < t → st (k - 2) (k + s) ≠ 0 :=
  fill_free _ (st_invariant _).1 free

private lemma choice_regular (n : ℕ) :
    (fill (st ((n + 2) - 2)) (n + 2) (n + 2)) = fill (st n) (n + 2) (n + 2) := by simp

lemma st_step (n x : ℕ) :
    st (n + 1) x =
      Function.update (fill (st n) (n + 2)) ((fill (st ((n + 2) - 2)) (n + 2) (n + 2))) ((n + 2) * (fill (st ((n + 2) - 2)) (n + 2) (n + 2))) x := by
  rw [choice_regular]
  rfl

lemma choice_eq_a {k : ℕ} (hk : 2 ≤ k) : (fill (st (k - 2)) k k) = a k := by
  unfold a
  rw [show k - 1 = (k - 2) + 1 by omega, st_step]
  simp only [show k - 2 + 2 = k by omega]
  rw [Function.update_of_ne (choice_gt hk).ne]

lemma occupied_next {n x : ℕ} (occupied : st n x ≠ 0) : st (n + 1) x ≠ 0 := by
  rw [st_step]
  by_cases target : x = (fill (st ((n + 2) - 2)) (n + 2) (n + 2))
  · subst x
    simpa only [Function.update_self] using
      (Nat.mul_pos (show 0 < n + 2 by omega)
        (lt_trans (show 0 < n + 2 by omega) (choice_gt (show 2 ≤ n + 2 by omega)))).ne'
  · rw [Function.update_of_ne target]
    by_cases here : x = n + 2
    · subst x
      rwa [fill_forced _ occupied]
    · rwa [fill_other _ here]

lemma occupied_later {m n x : ℕ} (hmn : m ≤ n) (occupied : st m x ≠ 0) :
    st n x ≠ 0 := by
  induction hmn with
  | refl => exact occupied
  | step _ ih => exact occupied_next ih

/-- An occupied, unprocessed position stores the product from an earlier step
whose chosen value is that position. This holds even after overwrites. -/
lemma future_history (n : ℕ) {x : ℕ} (future : n + 1 < x) (occupied : st n x ≠ 0) :
    ∃ j, 2 ≤ j ∧ j ≤ n + 1 ∧ (fill (st (j - 2)) j j) = x ∧ st n x = j * x := by
  induction n with
  | zero => exact (occupied (by simp [st, show x ≠ 1 by omega])).elim
  | succ n ih =>
    rw [st_step] at occupied ⊢
    by_cases written : x = (fill (st ((n + 2) - 2)) (n + 2) (n + 2))
    · exact ⟨n + 2, by omega, by omega, written.symm,
        by simp [written, Function.update_self]⟩
    · have same := Function.update_of_ne written ((n + 2) * (fill (st ((n + 2) - 2)) (n + 2) (n + 2)))
        (fill (st n) (n + 2))
      rw [same, fill_other _ (show x ≠ n + 2 by omega)] at occupied ⊢
      obtain ⟨j, low, high, hit, value⟩ := ih (by omega) occupied
      exact ⟨j, low, by omega, hit, value⟩

lemma pre_history {k x : ℕ} (hk : 2 ≤ k) (future : k ≤ x)
    (occupied : st (k - 2) x ≠ 0) :
    ∃ j, 2 ≤ j ∧ j < k ∧ a j = x ∧ st (k - 2) x = j * x := by
  obtain ⟨j, hj, hjk, hit, value⟩ := future_history (k - 2) (by omega) occupied
  exact ⟨j, hj, by omega, (choice_eq_a hj).symm.trans hit, value⟩

/-- At a free index the least available choice cannot collide. At a forced
collision the earlier producers of the index and its image are distinct. -/
lemma forced_collision_history {k : ℕ} (hk : 2 ≤ k)
    (collision : fill (st (k - 2)) k ((fill (st (k - 2)) k k)) ≠ 0) :
    ∃ j h, 2 ≤ j ∧ j < k ∧ 2 ≤ h ∧ h < k ∧ j ≠ h ∧
      a j = k ∧ a k = j * k ∧ a h = j * k ∧
      st (k - 2) k = j * k ∧ st (k - 2) (j * k) = h * (j * k) := by
  have ht := choice_gt hk
  rw [fill_other _ ht.ne'] at collision
  have forced : st (k - 2) k ≠ 0 := by
    intro free
    obtain ⟨t, _, zero, pick, _⟩ := choice_free_spec free
    exact collision (pick.symm ▸ zero)
  obtain ⟨j, hj, hjk, aj, vj⟩ := pre_history hk (le_refl k) forced
  obtain ⟨h, hh, hhk, ah, vh⟩ := pre_history hk ht.le collision
  have pick : (fill (st (k - 2)) k k) = j * k := (fill_forced _ forced).trans vj
  refine ⟨j, h, hj, hjk, hh, hhk, ?_, aj, (choice_eq_a hk).symm.trans pick,
    ah.trans pick, vj, ?_⟩
  · intro same
    exact ht.ne (aj.symm.trans ((congrArg a same).trans ah))
  · simpa only [pick] using vh

lemma forced_value {j : ℕ} (hj : 2 ≤ j) (forced : st (j-2) j ≠ 0) :
    ∃ i, 2 ≤ i ∧ i < j ∧ a i = j ∧ a j = i*j := by
  obtain ⟨i,hi,ltj,e,val⟩ := pre_history hj (le_refl j) forced
  exact ⟨i,hi,ltj,e,by
    rw [← choice_eq_a hj]
    simpa only [fill,if_neg forced] using val⟩

lemma distant_target_forced {k j z : ℕ} (hj : 2 ≤ j) (jk : j < k) (kz : k < z)
    (free : st (k-2) k = 0) (target : a j = z) : st (j-2) j ≠ 0 := by
  intro previousFree
  obtain ⟨u,hu,_,chosen,minimal⟩ := choice_free_spec previousFree
  rw [choice_eq_a hj, target] at chosen
  have gap : j+(k-j) = k := by omega
  have blocked := minimal (k-j) (by omega) (by omega)
  rw [gap] at blocked
  exact occupied_later (by omega : j-2 ≤ k-2) blocked free

/-- In a ratio of squares, cancelling the gcd of the bases exhibits the
square factors of the two coefficients with one common multiplier. -/
lemma square_ratio {q v r t : ℕ} (hq : 0 < q) (hr : 0 < r) (ht : 0 < t)
    (cross : q * r ^ 2 = v * t ^ 2) :
    ∃ d > 0, q = d * (t / r.gcd t) ^ 2 ∧ v = d * (r / r.gcd t) ^ 2 := by
  let g := r.gcd t
  let R := r / g
  let T := t / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left t hr
  have hT : 0 < T := Nat.div_gcd_pos_of_pos_right r ht
  have rg : R * g = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have tg : T * g = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  have reduced : q * R ^ 2 = v * T ^ 2 := by
    apply Nat.mul_right_cancel (pow_pos hg 2)
    calc
      q * R ^ 2 * g ^ 2 = q * (R * g) ^ 2 := by ring
      _ = v * (T * g) ^ 2 := by simpa only [rg, tg] using cross
      _ = v * T ^ 2 * g ^ 2 := by ring
  have cop : Nat.Coprime (T ^ 2) (R ^ 2) :=
    (Nat.coprime_div_gcd_div_gcd hg).symm.pow 2 2
  have dq : T ^ 2 ∣ q := cop.dvd_of_dvd_mul_right (by
    rw [reduced]
    exact Nat.dvd_mul_left _ _)
  obtain ⟨d, qd⟩ := dq
  have hd : 0 < d := by
    by_contra! zero
    have dz : d = 0 := by omega
    simp [dz] at qd
    omega
  refine ⟨d, hd, qd.trans (Nat.mul_comm _ _), ?_⟩
  apply Nat.mul_right_cancel (pow_pos hT 2)
  calc
    v * T ^ 2 = q * R ^ 2 := reduced.symm
    _ = d * R ^ 2 * T ^ 2 := by rw [qd]; ring


lemma short_free {s : ℕ} (hs : 2 ≤ s) (free : st (s-2) s = 0) : a s < 2*s := by
  obtain ⟨u,_,_,e,prev⟩ := choice_free_spec free
  rw [choice_eq_a hs] at e
  by_contra! h
  have sub : Finset.Ioo s (2*s) ⊆ (Finset.Ico 2 s).image a := by
    intro x hx
    simp only [Finset.mem_Ioo] at hx
    have occ := prev (x-s) (by omega) (by omega)
    rw [show s+(x-s)=x by omega] at occ
    obtain ⟨j,hj,hjs,aj,_⟩ := pre_history hs (by omega) occ
    exact Finset.mem_image.mpr ⟨j,Finset.mem_Ico.mpr ⟨hj,hjs⟩,aj⟩
  have hcard := (Finset.card_le_card sub).trans Finset.card_image_le
  simp at hcard
  omega

lemma seed_spacing {b c : ℕ} (hb : 2 ≤ b) (bc : b < c)
    (fb : st (b-2) b = 0) (fc : st (c-2) c = 0) : a b < c := by
  by_contra! h
  rcases h.eq_or_lt with he|hl
  · have e := (choice_eq_a hb).trans he.symm
    have occ : st (b-1) c ≠ 0 := by
      rw [show b-1=b-2+1 by omega, st_step]
      simp only [show b-2+2=b by omega,e,Function.update_self]
      exact (Nat.mul_pos (by omega) (by omega)).ne'
    exact occupied_later (by omega : b-1 ≤ c-2) occ fc
  · exact distant_target_forced hb bc hl fc rfl fb

lemma wide {b c : ℕ} (hb : 2 ≤ b) (bc : b < c)
    (fb : st (b-2) b = 0) (fc : st (c-2) c = 0) :
    b*a b + 8 < c*a c ∧ b*a b^2 + 8 < c*a c^2 := by
  have e := seed_spacing hb bc fb fc
  have h := choice_gt hb
  have g := choice_gt (show 2 ≤ c by omega)
  rw [choice_eq_a hb] at h
  rw [choice_eq_a (by omega)] at g
  have p : b*a b + 8 < c*a c := by
    nlinarith [Nat.mul_le_mul (show b+2 ≤ c by omega) (show a b+2 ≤ a c by omega)]
  exact ⟨p, by nlinarith [Nat.mul_le_mul (show b*a b+8 ≤ c*a c by omega) (show a b ≤ a c by omega)]⟩

lemma deep_not_special (x y : ℕ) :
    ¬ ((x^3*y^2)%4=2 ∨ (x^3*y^2)%9=3 ∨ (x^3*y^2)%9=6) := by
  have h4 : ∀ a b : Fin 4, (a.val^3*b.val^2)%4 ≠ 2 := by decide +kernel
  have h9 : ∀ a b : Fin 9, (a.val^3*b.val^2)%9 ≠ 3 ∧ (a.val^3*b.val^2)%9 ≠ 6 := by decide +kernel
  have g4 := h4 ⟨x%4,by omega⟩ ⟨y%4,by omega⟩
  have g9 := h9 ⟨x%9,by omega⟩ ⟨y%9,by omega⟩
  simp only [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] at g4 g9 ⊢
  tauto

lemma three_offsets (k : ℕ) :
    ∃ i j l : ℕ, 1 ≤ i ∧ i < j ∧ j < l ∧ l ≤ 9 ∧
      ((k+i)%4=2 ∨ (k+i)%9=3 ∨ (k+i)%9=6) ∧
      ((k+j)%4=2 ∨ (k+j)%9=3 ∨ (k+j)%9=6) ∧
      ((k+l)%4=2 ∨ (k+l)%9=3 ∨ (k+l)%9=6) := by
  have table : ∀ b : Fin 36, ∃ i j l : Fin 10, 1 ≤ i.val ∧ i.val < j.val ∧ j.val < l.val ∧
      ((b.val+i.val)%4=2 ∨ (b.val+i.val)%9=3 ∨ (b.val+i.val)%9=6) ∧
      ((b.val+j.val)%4=2 ∨ (b.val+j.val)%9=3 ∨ (b.val+j.val)%9=6) ∧
      ((b.val+l.val)%4=2 ∨ (b.val+l.val)%9=3 ∨ (b.val+l.val)%9=6) := by decide +kernel
  obtain ⟨i,j,l,hi,hj,hl,si,sj,sl⟩ := table ⟨k%36,by omega⟩
  have lift (x : ℕ) (s : (k%36+x)%4=2 ∨ (k%36+x)%9=3 ∨ (k%36+x)%9=6) :
      (k+x)%4=2 ∨ (k+x)%9=3 ∨ (k+x)%9=6 := by omega
  exact ⟨i.val,j.val,l.val,hi,hj,hl,by omega,lift _ si,lift _ sj,lift _ sl⟩

lemma shift_nine {k : ℕ} (hk : 2 ≤ k) (free : st (k-2) k = 0) : a k ≤ k+9 := by
  by_contra! h
  obtain ⟨u,_,_,e,prev⟩ := choice_free_spec free
  rw [choice_eq_a hk] at e
  let layer (b x : ℕ) := ∃ i : ℕ, 2 ≤ i ∧ st (i-2) i = 0 ∧ k+x = i*(a i)^b
  have classify (x : ℕ) (hx : 1 ≤ x) (xu : x ≤ 9)
      (hs : (k+x)%4=2 ∨ (k+x)%9=3 ∨ (k+x)%9=6) : layer 1 x ∨ layer 2 x := by
    obtain ⟨j,hj,jk,aj,_⟩ := pre_history hk (by omega) (prev x hx (by omega))
    obtain ⟨i,hi,ij,ai,hj'⟩ := forced_value hj (distant_target_forced hj jk (by omega) free aj)
    by_cases fi : st (i-2) i = 0
    · exact Or.inl ⟨i,hi,fi,by rw [pow_one,ai,← hj',aj]⟩
    obtain ⟨p,hp,pi,ap,hi'⟩ := forced_value hi fi
    by_cases fp : st (p-2) p = 0
    · exact Or.inr ⟨p,hp,fp,by rw [ap,← aj,hj',← ai,hi']; ring⟩
    obtain ⟨q,hq,qp,aq,hp'⟩ := forced_value hp fp
    have eq : k+x = p^3*q^2 := by rw [← aj,hj',← ai,hi',← ap,hp']; ring
    rw [eq] at hs
    exact (deep_not_special p q hs).elim
  have sep {b x y : ℕ} (hb : b = 1 ∨ b = 2) (hx : 1 ≤ x) (xy : x < y) (hy : y ≤ 9)
      (h1 : layer b x) (h2 : layer b y) : False := by
    obtain ⟨v,hv,fv,ev⟩ := h1
    obtain ⟨w,hw,fw,ew⟩ := h2
    rcases lt_trichotomy v w with vw|vw|wv
    · have a1 := wide hv vw fv fw
      rcases hb with rfl|rfl <;> (try simp only [pow_one] at ev ew) <;> omega
    · subst w; omega
    · have a1 := wide hw wv fw fv
      rcases hb with rfl|rfl <;> (try simp only [pow_one] at ev ew) <;> omega
  obtain ⟨i,j,l,hi,ij,jl,hl,si,sj,sl⟩ := three_offsets k
  have ij' := @sep 1 i j (Or.inl rfl) hi ij (by omega)
  have il' := @sep 1 i l (Or.inl rfl) hi (by omega) hl
  have jl' := @sep 1 j l (Or.inl rfl) (by omega) jl hl
  have ij'' := @sep 2 i j (Or.inr rfl) hi ij (by omega)
  have il'' := @sep 2 i l (Or.inr rfl) hi (by omega) hl
  have jl'' := @sep 2 j l (Or.inr rfl) (by omega) jl hl
  have ci := classify i hi (by omega) si
  have cj := classify j (by omega) (by omega) sj
  have cl := classify l (by omega) hl sl
  rcases ci with ci|ci
  · rcases cj with cj|cj
    · exact ij' ci cj
    rcases cl with cl|cl
    · exact il' ci cl
    · exact jl'' cj cl
  · rcases cj with cj|cj
    · rcases cl with cl|cl
      · exact jl' cj cl
      · exact il'' ci cl
    · exact ij'' ci cj

-- Free second seed. Only nine possible discriminants for each q,r.
def H1 : Prop :=
  ∀ q r t d : ℕ, 2 ≤ q → q < r → r < t → a q = r → a r = q*r →
    (st (q-2) q = 0 → r ≤ q+9) →
    st (t-2) t = 0 → a t = t+d → 1 ≤ d → d ≤ 9 → t+d < q*r →
    (2*t+d)^2 ≠ 4*q*r^2+d^2

-- Forced second seed. Both coefficients share the same square class.
def H2 : Prop :=
  ∀ v q r t d : ℕ, 2 ≤ v → v < q → q < r → r < t →
    a q = r → a r = q*r → a v = t → a t = v*t → v*t < q*r →
    (st (q-2) q = 0 → r ≤ q+9 ∧ st (v-2) v ≠ 0) →
    (st (v-2) v = 0 → t ≤ v+9) →
    0 < d → q = d*(t/r.gcd t)^2 → v ≠ d*(r/r.gcd t)^2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381464_c2.main := by
  intro h1 h2 k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_contra collision
    obtain ⟨r,s,hr,rk,hs,sk,_,ar,_,as,_,_⟩ := forced_collision_history hk collision
    have fs : st (s-2) s ≠ 0 := by
      intro free
      have low := Nat.mul_le_mul_right k hr
      have high := short_free hs free
      omega
    obtain ⟨t,ht,ts,ats,ast⟩ := forced_value hs fs
    have products : r*k = t*s := as.symm.trans ast
    have rt : r < t := by
      by_contra! htr
      have smaller := Nat.mul_le_mul_right s htr
      have larger := Nat.mul_lt_mul_of_pos_left sk (show 0 < r by omega)
      omega
    -- At time t, s was still vacant. A free r could not have skipped it.
    have fr : st (r-2) r ≠ 0 := by
      intro free
      obtain ⟨u,_,_,e,prev⟩ := choice_free_spec free
      rw [choice_eq_a hr,ar] at e
      have blocked := prev (s-r) (by omega) (by omega)
      rw [show r+(s-r)=s by omega] at blocked
      have fresh := ih t (by omega) ht
      rw [choice_eq_a ht,ats,fill_other _ ts.ne'] at fresh
      exact occupied_later (by omega : r-2 ≤ t-2) blocked fresh
    obtain ⟨q,hq,qr,aq,ark⟩ := forced_value hr fr
    have kprod := ar.symm.trans ark
    have cross : q*r^2 = t*s := by rw [← products,kprod]; ring
    by_cases ft : st (t-2) t = 0
    · have st9 := shift_nine ht ft
      have upper (f : st (q-2) q = 0) : r ≤ q+9 := by rw [← aq]; exact shift_nine hq f
      apply h1 q r t (s-t) hq qr rt aq ark upper ft (by omega) (by omega) (by omega) (by omega)
      rw [show 4*q*r^2=4*(q*r^2) by ring,cross]
      have eq : t+(s-t)=s := by omega
      nlinarith [congrArg (fun z : ℕ => 4*t*z) eq]
    obtain ⟨v,hv,vt,av,atv⟩ := forced_value ht ft
    have squares : q*r^2 = v*t^2 := by rw [cross,← ats,atv]; ring
    have vq : v < q := by
      by_contra! hqv
      have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left rt (by decide : 2 ≠ 0)) (show 0 < q by omega)
      have h' := Nat.mul_le_mul_right (t^2) hqv
      omega
    obtain ⟨d,hd,dq,dv⟩ := square_ratio (by omega) (by omega) (by omega) squares
    apply h2 v q r t d hv vq qr rt aq ark av atv (by omega) _ _ hd dq dv
    · intro fq
      exact ⟨by rw [← aq]; exact shift_nine hq fq, distant_target_forced hv vq (by omega) fq av⟩
    · intro fv
      rw [← av]
      exact shift_nine hv fv

end OMA.R_oeis_a381464_c2_R1
