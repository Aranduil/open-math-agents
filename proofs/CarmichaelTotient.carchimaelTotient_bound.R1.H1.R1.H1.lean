import OMAReductions.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1

namespace CTB

def pm : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | f + 1, b, e, m, acc =>
    if acc + e = acc then acc
    else pm f (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

lemma pm_spec (f : ℕ) : ∀ b e m acc : ℕ, e < 2 ^ f →
    pm f b e m acc % m = acc * b ^ e % m := by
  induction f with
  | zero =>
    intro b e m acc he
    have h0 : e = 0 := by simpa using he
    subst h0
    simp [pm]
  | succ f ih =>
    intro b e m acc he
    rw [pm]
    have he' : e < 2 ^ f * 2 := by rwa [pow_succ] at he
    split_ifs with h0 h1
    · have h0' : e = 0 := by omega
      subst h0'
      simp
    · have he2 : e / 2 < 2 ^ f := by omega
      rw [ih _ _ _ _ he2]
      obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      subst hk
      have h2 : (b * b % m) ^ k ≡ (b * b) ^ k [MOD m] := (Nat.mod_modEq _ _).pow _
      have h3 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
      have h4 := h3.mul h2
      have h5 : acc * b * (b * b) ^ k = acc * b ^ (2 * k + 1) := by
        rw [pow_succ, pow_mul, pow_two]; ring
      rw [h5] at h4
      exact h4
    · have he2 : e / 2 < 2 ^ f := by omega
      rw [ih _ _ _ _ he2]
      obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
      have hk2 : e / 2 = k := by omega
      rw [hk2]
      subst hk
      have h2 : (b * b % m) ^ k ≡ (b * b) ^ k [MOD m] := (Nat.mod_modEq _ _).pow _
      have h4 := (Nat.ModEq.refl acc (n := m)).mul h2
      have h5 : acc * (b * b) ^ k = acc * b ^ (2 * k) := by
        rw [pow_mul, pow_two]
      rw [h5] at h4
      exact h4

lemma lucasN (p a : ℕ) (hp : 1 < p) (h1 : a ^ (p - 1) % p = 1)
    (hq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) % p ≠ 1) : p.Prime := by
  have key : ∀ n : ℕ, ((a : ZMod p)) ^ n = 1 ↔ a ^ n % p = 1 := by
    intro n
    have h : ((a ^ n : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) ↔ a ^ n % p = 1 := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
    simpa using h
  exact lucas_primality p (a : ZMod p) ((key _).2 h1)
    (λ q hqp hqd h ↦ hq q hqp hqd ((key _).1 h))

def lcB (p a : ℕ) (qs : List ℕ) : Bool :=
  (pm p a (p - 1) p 1 % p == 1) &&
    qs.all (λ q ↦ pm p a ((p - 1) / q) p 1 % p != 1)

lemma validB (p a : ℕ) (qs : List ℕ) (hp : 1 < p) (h : lcB p a qs = true)
    (hqs : ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∈ qs) : p.Prime := by
  simp only [lcB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne] at h
  obtain ⟨h1, h2⟩ := h
  have hlt : ∀ e, e ≤ p - 1 → e < 2 ^ p := λ e he ↦
    lt_of_le_of_lt (le_trans he (Nat.sub_le _ _)) Nat.lt_two_pow_self
  apply lucasN p a hp
  · rw [pm_spec p _ _ _ _ (hlt _ le_rfl)] at h1
    simpa using h1
  · intro q hqp hqd
    have h3 := h2 q (hqs q hqp hqd)
    rw [pm_spec p _ _ _ _ (hlt _ (Nat.div_le_self _ _))] at h3
    simpa using h3

def dupB : List ℕ → Bool
  | [] => true
  | q :: qs => !(qs.contains q) && dupB qs

lemma nodupB : ∀ l : List ℕ, dupB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | q :: qs, h => by
    simp only [dupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.2 ⟨h.1, nodupB qs h.2⟩

def chk (L : List ℕ) (c a : ℕ) (qs : List ℕ) : Bool :=
  (c == 6 || c == 12) && dupB qs && qs.all (λ q ↦ L.contains q) &&
    lcB (c * qs.prod + 1) a (2 :: 3 :: qs)

abbrev Cl (c : ℕ) (S : Set ℕ) : Prop :=
  ∀ T : Finset ℕ, (∀ q ∈ T, q ∈ S) → (c * ∏ q ∈ T, q + 1).Prime → c * ∏ q ∈ T, q + 1 ∈ S

def Good (S : Set ℕ) (L : List ℕ) : Prop := ∀ q ∈ L, q ∈ S ∧ q.Prime


lemma stp (S : Set ℕ) (h6 : Cl 6 S) (h12 : Cl 12 S)
    (L : List ℕ) (hL : Good S L) (c a : ℕ) (qs : List ℕ) (h : chk L c a qs = true) :
    Good S ((c * qs.prod + 1) :: L) := by
  simp only [chk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hd⟩, hqsL⟩, hl⟩ := h
  have hnd := nodupB qs hd
  have hprod : ∏ q ∈ qs.toFinset, q = qs.prod := by
    rw [List.prod_toFinset _ hnd]; simp
  have hpos : 0 < qs.prod := List.prod_pos (λ q hq ↦ (hL q (hqsL q hq)).2.pos)
  have hc6 : 6 ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have hprime : (c * qs.prod + 1).Prime := by
    apply validB _ a (2 :: 3 :: qs) _ hl
    · intro r hr hrd
      rw [Nat.add_sub_cancel] at hrd
      rcases (Nat.Prime.dvd_mul hr).1 hrd with h | h
      · have h12' : r ∣ 2 ^ 2 * 3 := by
          rcases hc with rfl | rfl
          · exact h.trans (by norm_num)
          · exact h
        rcases (Nat.Prime.dvd_mul hr).1 h12' with h' | h'
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h')
          simp [this]
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h'
          simp [this]
      · obtain ⟨q, hq, hrq⟩ := (Prime.dvd_prod_iff hr.prime).1 h
        have := (Nat.prime_dvd_prime_iff_eq hr (hL q (hqsL q hq)).2).1 hrq
        subst this
        simp [hq]
    · nlinarith
  intro q hq
  rcases List.mem_cons.1 hq with rfl | hq
  · refine ⟨?_, hprime⟩
    rcases hc with rfl | rfl
    · have := h6 qs.toFinset (λ q hq ↦ (hL q (hqsL q (List.mem_toFinset.1 hq))).1)
        (by rw [hprod]; exact hprime)
      rwa [hprod] at this
    · have := h12 qs.toFinset (λ q hq ↦ (hL q (hqsL q (List.mem_toFinset.1 hq))).1)
        (by rw [hprod]; exact hprime)
      rwa [hprod] at this
  · exact hL q hq

lemma finish (S : Set ℕ) (N : ℕ) (L : List ℕ) (hL : Good S L)
    (h : (dupB L && Nat.ble N L.prod) = true) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p ∈ S) ∧ N ≤ ∏ p ∈ F, p := by
  rw [Bool.and_eq_true] at h
  refine ⟨L.toFinset, λ p hp ↦ (hL p (List.mem_toFinset.1 hp)).1, ?_⟩
  rw [List.prod_toFinset _ (nodupB L h.1)]
  simpa using Nat.le_of_ble_eq_true h.2

-- Each entry carries the proof for the whole list ending at that entry.
structure Chain where
  vals : List ℕ
  ok : ∀ S, Cl 6 S → Cl 12 S → Good S vals

def Chain.p (s : Chain) := s.vals.headD 0

def Chain.a (s : Chain) (c a : ℕ) (refs : List Chain)
    (h : chk s.vals c a (refs.map Chain.p) = true := by decide +kernel) : Chain :=
  ⟨(c * (refs.map Chain.p).prod + 1) :: s.vals, λ S u v ↦ stp S u v s.vals (s.ok S u v) c a (refs.map Chain.p) h⟩

def empty : Chain := ⟨[], λ _ _ _ _ h ↦ absurd h List.not_mem_nil⟩
def r0 := empty.a 6 3 []
def r1 := r0.a 12 2 []
def r2 := r1.a 6 3 [r0]
def r3 := r2.a 6 3 [r1]
def r4 := r3.a 12 5 [r1]
def r5 := r4.a 6 2 [r0, r1]
def r6 := r5.a 12 5 [r0, r1]
def r7 := r6.a 12 2 [r0, r2]
def r8 := r7.a 6 6 [r0, r3]
def r9 := r8.a 12 2 [r0, r3]
def r10 := r9.a 12 2 [r0, r5]
def r11 := r10.a 12 2 [r0, r6]
def r12 := r11.a 12 2 [r1, r2]
def r13 := r12.a 6 3 [r1, r3]
def r14 := r13.a 6 7 [r1, r5]
def r15 := r14.a 12 5 [r1, r5]
def r16 := r15.a 6 2 [r2, r4]
def r17 := r16.a 12 6 [r2, r4]
def r18 := r17.a 6 2 [r3, r4]
def r19 := r18.a 12 5 [r0, r1, r2]
def r20 := r19.a 12 6 [r0, r1, r3]
def r21 := r20.a 12 6 [r8]
def r22 := r21.a 6 3 [r13]
def r23 := r22.a 12 5 [r13, r15, r16]
def r24 := r23.a 12 2 [r2, r12, r14]
def r25 := r24.a 12 6 [r2, r10, r13]
def r26 := r25.a 12 2 [r4, r6, r18]
def r27 := r26.a 12 6 [r4, r18, r25]
def r28 := r27.a 12 2 [r2, r6, r8]
def r29 := r28.a 12 2 [r25]
def r30 := r29.a 12 2 [r15, r18, r21]
def r31 := r30.a 6 5 [r18, r22]
def r32 := r31.a 6 2 [r19, r21, r31]
def r33 := r32.a 6 6 [r1, r23]
def r34 := r33.a 12 5 [r3, r17, r24]
def r35 := r34.a 12 2 [r1, r5, r17]
def r36 := r35.a 12 2 [r5, r9, r22]
def r37 := r36.a 6 3 [r28]
def r38 := r37.a 6 3 [r36]
def r39 := r38.a 6 3 [r23, r30, r36]
def r40 := r39.a 6 5 [r38, r39]
def r41 := r40.a 12 5 [r5, r27, r33]
def r42 := r41.a 12 10 [r19, r27, r28]
def r43 := r42.a 12 2 [r12, r33, r34]
def r44 := r43.a 12 2 [r1, r26, r39]
def r45 := r44.a 6 2 [r8, r27, r28]
def r46 := r45.a 12 2 [r14, r41]
def r47 := r46.a 6 7 [r6, r26, r45]
def r48 := r47.a 12 2 [r3, r22, r43]
def r49 := r48.a 12 6 [r7, r16, r47]
def r50 := r49.a 6 5 [r35, r38, r45]
def r51 := r50.a 12 2 [r20, r29, r30]
def r52 := r51.a 12 2 [r29, r32]
def r53 := r52.a 6 3 [r10, r13, r47]
def r54 := r53.a 12 2 [r10, r11, r45]
def r55 := r54.a 6 2 [r10, r43, r53]
def r56 := r55.a 12 6 [r23, r49, r50]
def r57 := r56.a 12 5 [r8, r55]
def r58 := r57.a 6 2 [r42, r45, r51]
def r59 := r58.a 6 2 [r26, r58]
def r60 := r59.a 6 3 [r27, r41, r46]
def r61 := r60.a 6 3 [r3, r59]
def r62 := r61.a 12 2 [r38, r55]
def r63 := r62.a 6 2 [r46, r58]
def r64 := r63.a 6 3 [r1, r34, r60]
def r65 := r64.a 6 5 [r2, r15, r55]
def r66 := r65.a 12 2 [r22, r59]
def r67 := r66.a 12 2 [r17, r24, r63]
def r68 := r67.a 6 2 [r0, r5, r59]
def r69 := r68.a 6 2 [r16, r33, r59]
def r70 := r69.a 12 2 [r32, r40, r52]
def r71 := r70.a 6 3 [r32, r62]
def r73 := (r71.a 6 3 [r9, r56]).a 6 3 [r26, r37, r63]
def r74 := r73.a 12 2 [r14, r52, r65]
def r75 := r74.a 12 5 [r3, r73, r74]
def r76 := r75.a 6 3 [r11, r75]
def r77 := r76.a 12 2 [r25, r51, r76]
def r78 := r77.a 6 2 [r33, r64, r76]
def r79 := r78.a 6 3 [r16, r66, r75]
def r80 := r79.a 12 2 [r55, r59, r66]
def r82 := (r80.a 6 2 [r48, r79]).a 12 2 [r1, r51, r77]
def r83 := r82.a 6 3 [r63, r65, r74]
def r84 := r83.a 12 2 [r53, r83]
def r85 := r84.a 6 3 [r1, r4, r77]
def r86 := r85.a 12 2 [r21, r25, r76]
def r87 := r86.a 12 6 [r29, r49, r85]
def r88 := r87.a 6 2 [r2, r86]
def r89 := r88.a 6 3 [r37, r66, r76]
def r90 := r89.a 6 2 [r10, r88]
def r91 := r90.a 12 2 [r26, r31, r82]
def r93 := (r91.a 6 3 [r35, r49, r77]).a 12 2 [r17, r35, r90]
def r94 := r93.a 6 7 [r38, r46, r87]
def r95 := r94.a 6 2 [r0, r36, r77]
def r96 := r95.a 12 2 [r1, r76]
def r97 := r96.a 6 3 [r3, r14, r75]
def r98 := r97.a 12 2 [r35, r56, r76]
def r99 := r98.a 12 2 [r43, r61, r90]
def r100 := r99.a 6 3 [r40, r97]
def r101 := r100.a 6 5 [r28, r39, r80]
def r102 := r101.a 12 2 [r0, r39, r85]
def r103 := r102.a 6 2 [r3, r45, r101]
def r104 := r103.a 6 3 [r21, r86]
def r105 := r104.a 6 7 [r63, r100]
def r106 := r105.a 12 2 [r71, r87]
def r107 := r106.a 6 3 [r31, r65, r98]
def r108 := r107.a 12 6 [r63, r96]
def r109 := r108.a 6 2 [r40, r51, r108]
def r111 := (r109.a 12 6 [r0, r46, r84]).a 12 2 [r38, r57, r89]
def r112 := r111.a 6 2 [r22, r32, r89]
def r114 := (r112.a 6 6 [r43, r65, r78]).a 12 2 [r4, r52, r84]
def r115 := r114.a 6 2 [r31, r57, r96]
def r116 := r115.a 6 2 [r33, r43, r106]
def r117 := r116.a 12 5 [r14, r114]
def r118 := r117.a 12 2 [r25, r60, r83]
def r119 := r118.a 6 3 [r6, r39, r83]
def r121 := (r119.a 6 5 [r88, r104]).a 6 3 [r22, r62, r78]
def r122 := r121.a 12 2 [r14, r119]
def r123 := r122.a 12 2 [r7, r62, r115]
def r125 := (r123.a 6 3 [r9, r66, r108]).a 6 5 [r1, r43, r108]
def r127 := (r125.a 6 2 [r46, r121]).a 12 2 [r44, r106]
def r129 := (r127.a 6 11 [r13, r115]).a 6 2 [r6, r10, r78]
def r131 := (r129.a 12 2 [r39, r40, r106]).a 12 2 [r5, r54, r118]
def r132 := r131.a 6 5 [r43, r69, r85]
def r134 := (r132.a 6 2 [r29, r46, r107]).a 12 2 [r29, r61, r97]
def r136 := (r134.a 6 3 [r0, r71, r76]).a 12 5 [r31, r60, r100]
def r137 := r136.a 6 3 [r36, r51, r115]
def r139 := (r137.a 12 5 [r17, r47, r116]).a 12 7 [r7, r50, r129]
def r141 := (r139.a 12 2 [r28, r55, r82]).a 6 3 [r44, r65, r134]
def r142 := r141.a 12 6 [r38, r49, r78]
def r143 := r142.a 6 13 [r20, r60, r105]
def r144 := r143.a 12 5 [r29, r47, r112]
def r145 := r144.a 12 6 [r5, r44, r103]
def r146 := r145.a 12 2 [r54, r67, r90]
def r148 := (r146.a 6 5 [r7, r10, r127]).a 6 3 [r16, r69, r103]
def r149 := r148.a 12 5 [r33, r144]
def r151 := (r149.a 6 3 [r1, r49, r114]).a 12 7 [r2, r24, r143]
def r153 := (r151.a 12 2 [r36, r52, r121]).a 12 2 [r14, r63, r91]
def r154 := r153.a 12 2 [r41, r51, r94]
def r156 := (r154.a 12 2 [r29, r41, r123]).a 6 3 [r55, r137]
def r157 := r156.a 12 2 [r0, r32, r109]
def r158 := r157.a 12 6 [r36, r146]
def r159 := r158.a 6 2 [r19, r58, r139]
def r160 := r159.a 6 2 [r33, r64, r100]
def r162 := (r160.a 12 2 [r45, r145]).a 12 2 [r17, r57, r89]
def r164 := (r162.a 12 2 [r31, r57, r148]).a 12 5 [r52, r73, r96]
def r166 := (r164.a 6 3 [r22, r67, r94]).a 6 3 [r40, r54, r107]
def r168 := (r166.a 12 2 [r13, r64, r103]).a 6 3 [r7, r48, r157]
def r169 := r168.a 6 3 [r36, r70, r144]
def r171 := (r169.a 12 2 [r30, r160]).a 12 2 [r15, r62, r79]
def r172 := r171.a 12 6 [r52, r54, r117]
def r174 := (r172.a 12 2 [r26, r45, r83]).a 12 2 [r11, r159]
def r176 := (r174.a 6 2 [r12, r169]).a 12 11 [r6, r21, r158]
def r177 := r176.a 6 2 [r24, r33, r145]
def r178 := r177.a 12 2 [r4, r51, r108]
def r180 := (r178.a 12 2 [r28, r33, r127]).a 6 2 [r8, r48, r139]
def r181 := r180.a 6 3 [r19, r172]
def r182 := r181.a 12 2 [r4, r180]
def r183 := r182.a 12 5 [r11, r30, r84]
def r185 := (r183.a 12 2 [r19, r56, r105]).a 6 2 [r30, r51, r160]
def r186 := r185.a 6 2 [r0, r154]
def r188 := (r186.a 12 6 [r39, r73, r82]).a 6 2 [r6, r40, r144]
def r190 := (r188.a 6 7 [r24, r26, r154]).a 12 7 [r31, r55, r91]
def r192 := (r190.a 6 11 [r28, r48, r131]).a 6 13 [r29, r178]
def r194 := (r192.a 6 3 [r14, r39, r154]).a 6 3 [r30, r43, r132]
def r195 := r194.a 6 3 [r22, r39, r91]
def r197 := (r195.a 6 2 [r15, r29, r194]).a 6 2 [r60, r66, r87]
def r199 := (r197.a 12 2 [r41, r181]).a 12 5 [r23, r32, r159]
def r201 := (r199.a 12 6 [r22, r162]).a 12 5 [r2, r35, r149]
def r202 := r201.a 6 3 [r8, r49, r101]
def r204 := (r202.a 6 3 [r33, r60, r136]).a 6 3 [r4, r61, r129]
def r206 := (r204.a 6 2 [r50, r60, r76]).a 12 2 [r16, r54, r122]
def r207 := r206.a 6 3 [r4, r68, r103]
def r209 := (r207.a 6 2 [r28, r65, r91]).a 12 2 [r7, r52, r142]
def r211 := (r209.a 12 2 [r41, r44, r183]).a 12 2 [r9, r58, r177]
def r213 := (r211.a 12 2 [r22, r197]).a 12 5 [r3, r70, r95]
def r215 := (r213.a 12 2 [r32, r51, r172]).a 12 2 [r37, r202]
def r217 := (r215.a 6 22 [r52, r61, r117]).a 6 3 [r2, r4, r207]
def r219 := (r217.a 6 2 [r35, r45, r145]).a 6 3 [r31, r53, r182]
def r221 := (r219.a 12 2 [r16, r54, r186]).a 6 3 [r21, r67, r91]
def r223 := (r221.a 6 3 [r28, r50, r125]).a 12 2 [r6, r213]
def r224 := r223.a 6 10 [r31, r64, r177]
def r226 := (r224.a 6 5 [r24, r33, r102]).a 6 5 [r12, r35, r112]
def r228 := (r226.a 6 3 [r31, r192]).a 6 5 [r0, r25, r181]
def r229 := r228.a 12 5 [r3, r195]
def r230 := r229.a 6 3 [r24, r217]
def r231 := r230.a 6 3 [r3, r13, r108]
def r232 := r231.a 6 3 [r11, r178]
def r234 := (r232.a 6 3 [r27, r42, r168]).a 12 2 [r24, r39, r183]
def r235 := r234.a 6 3 [r8, r11, r231]
def r236 := r235.a 6 2 [r41, r231]
def r238 := (r236.a 6 6 [r7, r11, r146]).a 12 5 [r0, r52, r229]
def r240 := (r238.a 12 2 [r23, r68, r134]).a 12 2 [r35, r70, r78]
def r242 := (r240.a 12 2 [r13, r22, r235]).a 6 3 [r7, r60, r119]
def r244 := (r242.a 6 5 [r43, r224]).a 12 5 [r0, r232]
def r246 := (r244.a 6 3 [r9, r45, r230]).a 6 3 [r41, r59, r137]
def r248 := (r246.a 6 7 [r10, r37, r99]).a 12 6 [r20, r44, r204]
def r250 := (r248.a 12 10 [r20, r59, r88]).a 12 6 [r16, r39, r94]
def r252 := (r250.a 6 2 [r42, r236]).a 6 2 [r24, r32, r122]

end CTB

theorem OMA.solution : OMA.R_CarmichaelTotient_carchimaelTotient_bound_R1_H1_R1.H1 := by
  intro S h6 h12
  refine CTB.finish S _ CTB.r252.vals (CTB.r252.ok S h6 h12) ?_
  decide +kernel
