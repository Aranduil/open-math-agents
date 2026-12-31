import OMAStatements.S_bb6_2e20

-- Reduction bb6-2e20.R1 of the six-state machine 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD: does it ever halt?
-- Credit: @Pampasgras; the analysis of the halt (C on 0 in front of an odd block of 1s, and the two local events behind
-- it) is by @SirMacke and @perturbedmuffin.
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.
-- `main` proves that a halt needs state B on 0 with `0 1` next on its right and `0 1 1 1 1` next on its left. The two
-- hypotheses split this by the block of 1s on the left: H1 is the block of exactly five, H2 says no other block occurs.
-- Proof of `main`: (1) a kernel-checked table of windows (5 cells left, 7 cells right) that every step keeps, except
-- after this event; it excludes shorter blocks, more zeros, and B on 0 with 1 0 around it. (2) For each state a parity
-- fact: outside this event a left sweep always leaves an even block of 1s in front of C on 0, so F never reads 0.
-- Tests (computed, not proved): the event does not occur in the first 1.2 * 10^10 steps. On 60000 random tapes with the
-- real left end and blocks 0, 1, 3 there were 2417 halts, 1798 right after an H1 event and 619 after an H2 event.
-- Random tapes that keep the real statistics of 4 neighbouring blocks showed no event (133000 tapes).

namespace OMA.R_bb6_2e20_R1
open OMA.S_bb6_2e20

/-- State B never stands on 0 with `0 1` next on its right and `0 1 1 1 1 1 0` (exactly five 1s) next on its left. -/
def H1 : Prop := ∀ (n : ℕ) (l r : List Bool),
  run n = some ⟨.B, false :: true :: true :: true :: true :: true :: l, false, false :: true :: r⟩ → l.headD false ≠ false

/-- If state B stands on 0 with `0 1` next on its right and `0 1 1 1 1` next on its left, then the block on the left has
exactly five 1s. -/
def H2 : Prop := ∀ (n : ℕ) (l r : List Bool),
  run n = some ⟨.B, false :: true :: true :: true :: true :: l, false, false :: true :: r⟩ →
    ∃ t, l = true :: t ∧ t.headD false = false

/-- Kernel-checked table. `S a L R` lists the windows that can occur: `a` is the state and the scanned cell, `L` the next 5 cells on the
left, `R` the next 7 on the right, coded in base 3 with digit 2 for the blank. `U` and `V` hold the windows further out.
Every move stays inside the table; B on 0 is not followed further when 0 comes next on its right. -/
theorem table_exists : ∃ (A C : List ℕ) (S : ℕ → ℕ → ℕ → Bool) (U V : ℕ → Bool),
    (∀ a L R, S a L R = true → L ∈ A ∧ R ∈ C) ∧
    (([(0, 2, 1), (2, 4, 1), (3, 0, 1), (4, 6, 0), (6, 8, 1), (7, 10, 1), (9, 2, 0), (11, 6, 1)] : List (ℕ × ℕ × ℕ)).all fun x =>
      A.all fun L => C.all fun R => !S x.1 L R ||
        (x.1 == 2 && R % 3 == 0) || (U L && (List.range 3).all fun y => !V (R / 3 + 729 * y) ||
          S (x.2.1 + (if R % 3 = 1 then 1 else 0))
            ((if x.2.2 = 1 then 1 else if L % 3 = 2 then 2 else 0) + 3 * (L % 81)) (R / 3 + 729 * y))) = true ∧
    (([(1, 4, 0), (5, 8, 1), (8, 4, 1)] : List (ℕ × ℕ × ℕ)).all fun x =>
      A.all fun L => C.all fun R => !S x.1 L R ||
        (V R && (List.range 3).all fun y => !U (L / 3 + 81 * y) ||
          S (x.2.1 + (if L % 3 = 1 then 1 else 0)) (L / 3 + 81 * y)
            ((if x.2.2 = 1 then 1 else if R % 3 = 2 then 2 else 0) + 3 * (R % 729)))) = true ∧
    (A.all fun L => C.all fun R => !S 2 L R ||
      ((R % 3 != 0 || (L == 120 && R / 3 % 3 == 1)) && (R % 3 != 2 || L % 3 == 1 || L % 27 == 12))) = true ∧
    S 2 112 2186 = true ∧
    U 118 = true ∧ U 201 = true ∧ U 229 = true ∧ U 238 = true ∧ U 241 = true ∧ U 242 = true ∧ U 242 = true ∧ V 2186 = true := by
  obtain ⟨A, hA⟩ : ∃ A : List ℕ, A =
    [9, 10, 12, 13, 28, 30, 31, 36, 37, 39, 40, 82, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121,
    199, 201, 202, 226, 228, 229, 237, 238, 241, 242] := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : List ℕ, C =
    [84, 85, 90, 91, 93, 94, 252, 253, 256, 271, 273, 274, 280, 282, 283, 333, 334, 337, 352, 354, 355, 360, 361,
    363, 364, 757, 759, 760, 813, 814, 819, 820, 822, 823, 840, 841, 846, 847, 849, 850, 981, 982, 985, 1000, 1002,
    1003, 1009, 1011, 1012, 1056, 1057, 1062, 1063, 1065, 1066, 1081, 1083, 1084, 1089, 1090, 1092, 1093, 1710,
    1711, 1714, 1729, 1731, 1732, 1738, 1740, 1741, 1785, 1786, 1791, 1792, 1794, 1795, 1810, 1812, 1813, 1818,
    1819, 1821, 1822, 2028, 2029, 2034, 2035, 2037, 2038, 2053, 2055, 2056, 2061, 2062, 2064, 2065, 2134, 2136,
    2137, 2142, 2143, 2145, 2146, 2169, 2170, 2172, 2173, 2181, 2182, 2185, 2186] := ⟨_, rfl⟩
  refine ⟨A, C, fun a L R => A.contains L && (C.contains R &&
    (0x20028000fff06c93302806c06800300033302810300002c00800002c06c80302002c0280002330280010000000000000003000000023603ac002fef3ac32300836c02820300032318830300034c0000023ec3ac30300036c02800232318830300000000002000833000800237022c002fff22c32300827c028023008b3302832300823c0280003fc22c32300823c028000333028323008000000000020a00020000020028000aab02c823028068028803020a2302880102002802800002802880102002802800022302880102000020022000832000800236022c002fef22c3232083ec228303000b2322830300036c2280023ec22c30320036c228002323228303000000000000020a00020000020028000aab02c823028068028003000a230280010000280280000280288010200280280002230280010000001021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c18000230318030300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000000020022000832000800236022c002fef22cb230283ec028323008b2302832300836c0280023ec22cb2302836c028002323028323008000000000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200001021c0000300000002340384002fcf38c3230083cc00030300030318030300034c0000023cc38c30300034c00000230318030300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000002882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000000000003000000023403840027453842030002040002010003011802020002040000003443842030002040000003011802020000002002200083200080023603ac002fef3acb232283ec228323008b233a832300836c2280023ec3acb2322836c2280023233a8323008000000000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200001021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c18000230318030300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000002882002000803000800003022c000abb22c823028078028023008a330280210080380280000b822c823028038028000233028021008020800000020a00020000020028000aab02c823028068028803020a23028801020028028000028028801020028028000223028801020000000000000300000002340384002745384203000204000201000301180202000204000000344384203000204000000301180202000380200200000300000002340384002fef38c3232083cc200303000b2338830300034c2000023cc38c30320034c2000023233883030000000000000002000000000200280002280288200280280080000002200280000000280080000280288000200200080002200280000001801021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c180002303180303000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000000020008030008000030008000030008000000030008000000030008000000030008000030008000000030008000030008000000000000000020a00020000000020000aab02c023008048020003000a230280010000080200000080280010000080200002230280010000002002200083300080023703ac002fff3acb232283fc228323008b333a832300837c2280023fc3acb2322837c2280023333a8323008000000000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200001021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c18000230318030300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000002882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a23028801020028028000028028801020028028000223028801020000000000000300000002340384002745384203000204000201000301180202000204000000344384203000204000000301180202000380200200000300000002340384002fef38c3232083cc200303000b2338830300034c2000023cc38c30320034c2000023233883030000000000000002000000000200280002280288200280280080000002200280000000280080000280288000200200080002200280000001801021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c180002303180303000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000000020008030008000030008000030008000000030008000000030008000000030008000030008000000030008000030008000000000000000020a00020000000020000aab02c023008048020003000a2302800100000802000000802800100000802000022302800100001000002000803000800027022c000eff22c8230282fc028023008b3302802300827c0280002fc22c82302827c028000233028021008000000000020a00020000020028000aab02c823028068028803020a2302880102002802800002802880102002802800022302880102000000004000030000000234038400274538420300034400020300030118020200034400000234438420300034400000230118020200003882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000000000003000000023403840027453842030002040002010003011802020002040000003443842030002040000003011802020000002002000002000000002000000002000002000002000002000002000002000002000000002000002000002000000002000002000000001021c0000100000002340204002fcf20c1230083cc00010300030300010300034c0000023cc20c10300034c0000021030001030000000000000000000000000200280002280288200280280080000000200080000000280080000280288000200200080000200080000000002002200083300080023703ac002fff3acb232283fc228323008b333a832300837c2280023fc3acb2322837c2280023333a8323008000000000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200001021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c18000230318030300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000002882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a23028801020028028000028028801020028028000223028801020000000000000300000002340384002745384203000204000201000301180202000204000000344384203000204000000301180202000380200200000300000002340384002fef38c3232083cc200303000b2338830300034c2000023cc38c30320034c2000023233883030000000000000002000000000200280002280288200280280080000002200280000000280080000280288000200200080002200280000001801021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c180002303180303000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000000020008030008000030008000030008000000030008000000030008000000030008000030008000000030008000030008000000000000000020a00020000000020000aab02c023008048020003000a2302800100000802000000802800100000802000022302800100001000002000803000800027022c000eff22c8230282fc028023008b3302802300827c0280002fc22c82302827c028000233028021008000000000020a00020000020028000aab02c823028068028803020a2302880102002802800002802880102002802800022302880102000000004000030000000234038400274538420300034400020300030118020200034400000234438420300034400000230118020200003882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000000000003000000023403840027453842030002040002010003011802020002040000003443842030002040000003011802020000002002000002000000002000000002000002000002000002000002000002000002000000002000002000002000000002000002000000001021c0000100000002340204002fcf20c1230083cc00010300030300010300034c0000023cc20c10300034c000002103000103000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000200200000300000002340384002fef38cb232083ec208303000b2338830300034c2000023cc38cb0320036c208002323388303000000000000000a00000000020028000aab02c823028068028803000a230288010000280080000280288010200280280002230288010000001021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c180002303180303000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000000020008030008000030008000030008020008030008020008030008020008030008000030008020008030008000030008020008000800000020a00020000000020000aab02c823028048020803020a23028801020008020000008028801020008020000223028801020380200200000300000002340384002fef38c3232083cc200303000b2338830300034c2000023cc38c30320034c2000023233883030000000000000002000000000200280002280288200280280080000002200280000000280080000280288000200200080002200280000001801021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c180002303180303000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000000020008030008000030008000030008000000030008000000030008000000030008000030008000000030008000030008000000000000000020a00020000000020000aab02c023008048020003000a2302800100000802000000802800100000802000022302800100002882002000802000800002022c000aab22c823028068028023008a230280210080280280000a822c823028028028000223028021008020800000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000000000003000000023403840027453842030002040002010003011802020002040000003443842030002040000003011802020000000000200080300080022702ac002eff2aca230282fc028023008b330a822300827c0280022fc2aca2302827c0280022330a8223008000000000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000020c0000300000002340384002fcf38c3230883cc08020300030318030300034c0800023cc38c30308034c08000230318030300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000002882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000000000003000000023403840027453842030002040002010003011802020002040000003443842030002040000003011802020000002002000002000000002002000002002002002002002002000002002002000002002000002002002002002002000002002002000000801021c0000100000002340384002fcf38c1231883cc18010300030318010300034c1800023cc38c10318034c18000210318010300000000000000000000000002002800022802882002802800800000002000800000002800800002802880002002000800002000800000001000002000803000800027022c000eff22c8230282fc028023008b3302802300827c0280002fc22c82302827c028000233028021008000000000020a00020000020028000aab02c823028068028803020a2302880102002802800002802880102002802800022302880102000000004000030000000234038400274538420300034400020300030118020200034400000234438420300034400000230118020200003882002000803000800003023c000abb23c833028078028033008a330380310080380280000b823c833028038028000233038031008020800000020a00020000020028000aab02c823028068028803020a230288010200280280000280288010200280280002230288010200000000000003000000023403840027453842030002040002010003011802020002040000003443842030002040000003011802020000002002000002000000002000000002000002000002000002000002000002000002000000002000002000002000000002000002000000001021c0000100000002340204002fcf20c1230083cc00010300030300010300034c0000023cc20c10300034c000002103000103000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000380200200000300000002340384002fef38c3232083cc200303000b2338830300034c2000023cc38c30320034c2000023233883030000000000000002000000000200280002280288200280280080000002200280000000280080000280288000200200080002200280000001801021c0000300000002340384002fcf38c3231883cc18030300030318030300034c1800023cc38c30318034c180002303180303000000000000000000000000020028000228028820028028008000000020008000000028008000028028800020020008000020008000000000000020008030008000030008000030008000000030008000000030008000000030008000030008000000030008000030008000000000000000020a00020000000020000aab02c023008048020003000a23028001000008020000008028001000008020000223028001000 : ℕ).testBit (a + 12 * (A.idxOf L + 36 * C.idxOf R))),
    fun L => ([9, 10, 12, 13, 30, 31, 36, 37, 39, 40, 84, 85, 90, 91, 93, 94, 108, 109, 111, 112, 117, 118, 120, 121, 201,
    202, 228, 229, 237, 238, 241, 242] : List ℕ).contains L,
    fun R => ([84, 85, 90, 91, 93, 94, 252, 253, 271, 273, 274, 280, 282, 283, 333, 334, 352, 354, 355, 360, 361, 363, 364,
    757, 759, 760, 813, 814, 819, 820, 822, 823, 840, 841, 846, 847, 849, 850, 981, 982, 1000, 1002, 1003, 1009,
    1011, 1012, 1056, 1057, 1062, 1063, 1065, 1066, 1081, 1083, 1084, 1089, 1090, 1092, 1093, 1710, 1711, 1729,
    1731, 1732, 1738, 1740, 1741, 1785, 1786, 1791, 1792, 1794, 1795, 1810, 1812, 1813, 1818, 1819, 1821, 1822,
    2028, 2029, 2034, 2035, 2037, 2038, 2053, 2055, 2056, 2061, 2062, 2064, 2065, 2134, 2136, 2137, 2142, 2143,
    2145, 2146, 2169, 2170, 2172, 2173, 2181, 2182, 2185, 2186] : List ℕ).contains R,
    fun a L R h => ?_, ?_⟩
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact ⟨h.1, h.2.1⟩
  · subst hA hC
    decide +kernel

/-- One base-3 digit per cell: 1 and 0 for the cell, 2 when no 1 follows. -/
theorem digit_exists : ∃ d : List Bool → ℕ, (∀ r, d r < 3) ∧ (∀ r, d r = 1 ↔ r.headD false = true) ∧
    (∀ r, d r = 2 ↔ true ∉ r) ∧ (∀ r, d (true :: r) = 1) ∧ (∀ r, d (false :: r) = if d r = 2 then 2 else 0) := by
  refine ⟨fun r => if true ∈ r then (if r.headD false = true then 1 else 0) else 2, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    dsimp only
    split <;> [split <;> omega; omega]
  · intro r
    dsimp only
    by_cases h : true ∈ r
    · simp only [h, if_true]
      split <;> simp_all
    · simp only [h, if_false]
      constructor
      · intro h2
        omega
      · intro h2
        rcases r with _ | ⟨a, t⟩
        · simp at h2
        · simp only [List.headD_cons] at h2
          subst h2
          simp at h
  · intro r
    dsimp only
    by_cases h : true ∈ r
    · simp only [h, if_true, not_true_eq_false, iff_false]
      split <;> omega
    · simp [h]
  · intro r
    simp
  · intro r
    by_cases h : true ∈ r <;> simp [h]
    split <;> simp

/-- The window invariant. It is kept by every step, except from B on 0 with 0 next on its right and a 1 further right. -/
theorem window_invariant : ∃ I : Cfg → Prop,
    I ⟨.B, [true, true, false, true, true, true, false], false, []⟩ ∧
    (∀ c e, I c → (c.q = .B → c.h = false → c.r.headD false = false → true ∉ c.r) → step c = some e → I e) ∧
    (∀ l r, I ⟨.B, l, false, r⟩ → (r.headD false = false → true ∈ r →
        (∃ t, l = false :: true :: true :: true :: true :: t) ∧ ∃ t, r = false :: true :: t) ∧
      (true ∉ r → l.headD false = true ∨ ∃ t, l = false :: true :: true :: t)) := by
  obtain ⟨A, C, S, U, V, hAC, hR, hL, hB, h0, START⟩ := table_exists
  obtain ⟨d, dl, d1, d2, dt, df⟩ := digit_exists
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
    beq_iff_eq] at hR hL hB
  -- windows of 5 and 7 cells
  obtain ⟨X, hX⟩ : ∃ X : List Bool → ℕ, ∀ l, X l = d l + 3 * d l.tail + 9 * d l.tail.tail + 27 * d l.tail.tail.tail +
      81 * d l.tail.tail.tail.tail := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : List Bool → ℕ, ∀ r, Y r = d r + 3 * d r.tail + 9 * d r.tail.tail + 27 * d r.tail.tail.tail +
      81 * d r.tail.tail.tail.tail + 243 * d r.tail.tail.tail.tail.tail +
      729 * d r.tail.tail.tail.tail.tail.tail := ⟨_, fun _ => rfl⟩
  have X3 (l) : X l % 3 = d l := by have := dl l; rw [hX]; omega
  have Y3 (r) : Y r % 3 = d r := by have := dl r; rw [hY]; omega
  have Xt (l) : ∃ y < 3, X l.tail = X l / 3 + 81 * y := by
    have := dl l
    exact ⟨d l.tail.tail.tail.tail.tail, dl _, by rw [hX, hX]; omega⟩
  have Yt (r) : ∃ y < 3, Y r.tail = Y r / 3 + 729 * y := by
    have := dl r
    exact ⟨d r.tail.tail.tail.tail.tail.tail.tail, dl _, by rw [hY, hY]; omega⟩
  have dc (b : Bool) (l) : d (b :: l) = if b.toNat = 1 then 1 else if d l = 2 then 2 else 0 := by
    cases b
    · simpa using df l
    · simpa using dt l
  have Xc (b : Bool) (l) : X (b :: l) = (if b.toNat = 1 then 1 else if X l % 3 = 2 then 2 else 0) + 3 * (X l % 81) := by
    have := dl l; have := dl l.tail; have := dl l.tail.tail; have := dl l.tail.tail.tail
    rw [X3, ← dc, hX, hX]
    simp only [List.tail_cons]
    omega
  have Yc (b : Bool) (r) : Y (b :: r) = (if b.toNat = 1 then 1 else if Y r % 3 = 2 then 2 else 0) + 3 * (Y r % 729) := by
    have := dl r; have := dl r.tail; have := dl r.tail.tail; have := dl r.tail.tail.tail
    have := dl r.tail.tail.tail.tail; have := dl r.tail.tail.tail.tail.tail
    rw [Y3, ← dc, hY, hY]
    simp only [List.tail_cons]
    omega
  have hd (r : List Bool) : (if d r = 1 then 1 else 0) = (r.headD false).toNat := by
    by_cases h : r.headD false = true
    · rw [if_pos ((d1 r).2 h), h]; rfl
    · rw [if_neg (fun e => h ((d1 r).1 e)), Bool.eq_false_iff.2 h]; rfl
  -- one move to the right or to the left inside the table
  have mr (a n : ℕ) (b : Bool) (hm : (a, n, b.toNat) ∈ [(0, 2, 1), (2, 4, 1), (3, 0, 1), (4, 6, 0), (6, 8, 1),
      (7, 10, 1), (9, 2, 0), (11, 6, 1)]) (l r) (ht : S a (X l) (Y r) = true)
      (hn : ¬(a = 2 ∧ d r = 0)) (hv : V (Y r.tail) = true) : U (X l) = true ∧
      S (n + (r.headD false).toNat) (X (b :: l)) (Y r.tail) = true := by
    have h := hR _ hm _ (hAC _ _ _ ht).1 _ (hAC _ _ _ ht).2
    rw [ht, Y3] at h
    rcases h with (h | h) | h
    · simp at h
    · exact absurd h hn
    · obtain ⟨y, hy, e⟩ := Yt r
      refine ⟨h.1, ?_⟩
      have h2 := h.2 y hy
      rw [← e, hv] at h2
      rw [Xc, ← hd]
      simpa using h2
  have ml (a n : ℕ) (b : Bool) (hm : (a, n, b.toNat) ∈ [(1, 4, 0), (5, 8, 1), (8, 4, 1)]) (l r)
      (ht : S a (X l) (Y r) = true) (hu : U (X l.tail) = true) :
      V (Y r) = true ∧ S (n + (l.headD false).toNat) (X l.tail) (Y (b :: r)) = true := by
    have h := hL _ hm _ (hAC _ _ _ ht).1 _ (hAC _ _ _ ht).2
    rw [ht, X3] at h
    rcases h with h | h
    · simp at h
    · obtain ⟨y, hy, e⟩ := Xt l
      refine ⟨h.1, ?_⟩
      have h2 := h.2 y hy
      rw [← e, hu] at h2
      rw [Yc, ← hd]
      simpa using h2
  have dt' (l : List Bool) (i : ℕ) : l.tail.drop i = l.drop (i + 1) := by rw [← List.drop_one, List.drop_drop, Nat.add_comm]
  refine ⟨fun c => S (State.rec 0 2 4 6 8 10 c.q + c.h.toNat) (X c.l) (Y c.r) = true ∧
    (∀ i, U (X (c.l.drop (i + 1))) = true) ∧ (∀ i, V (Y (c.r.drop (i + 1))) = true), ?_, ?_, ?_⟩
  · have e0 : d [] = 2 := (d2 []).2 (by simp)
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, v1⟩ := START
    refine ⟨by simpa [hX, hY, dt, df, e0] using h0, fun i => ?_, fun i => by simpa [hY, e0] using v1⟩
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [hX, dt, df, e0, u1, u2, u3, u4, u5, u6]
  · rintro ⟨q, l, h, r⟩ e ⟨hT, hU, hV⟩ hx hs
    have hV0 : V (Y r.tail) = true := by simpa using hV 0
    have hU0 : U (X l.tail) = true := by simpa using hU 0
    have right (a n : ℕ) (b : Bool) (q' : State) (hq : n = State.rec 0 2 4 6 8 10 q')
        (hm : (a, n, b.toNat) ∈ [(0, 2, 1), (2, 4, 1), (3, 0, 1), (4, 6, 0), (6, 8, 1),
      (7, 10, 1), (9, 2, 0), (11, 6, 1)]) (ht : S a (X l) (Y r) = true) (hn : ¬(a = 2 ∧ d r = 0)) :
        S (State.rec 0 2 4 6 8 10 q' + (r.headD false).toNat) (X (b :: l)) (Y r.tail) = true ∧
        (∀ i, U (X ((b :: l).drop (i + 1))) = true) ∧ (∀ i, V (Y (r.tail.drop (i + 1))) = true) := by
      have k := mr a n b hm l r ht hn hV0
      refine ⟨hq ▸ k.2, fun i => ?_, fun i => by rw [dt']; exact hV _⟩
      rcases i with _ | i
      · simpa using k.1
      · simpa using hU i
    have left (a n : ℕ) (b : Bool) (q' : State) (hq : n = State.rec 0 2 4 6 8 10 q')
        (hm : (a, n, b.toNat) ∈ [(1, 4, 0), (5, 8, 1), (8, 4, 1)]) (ht : S a (X l) (Y r) = true) :
        S (State.rec 0 2 4 6 8 10 q' + (l.headD false).toNat) (X l.tail) (Y (b :: r)) = true ∧
        (∀ i, U (X (l.tail.drop (i + 1))) = true) ∧ (∀ i, V (Y ((b :: r).drop (i + 1))) = true) := by
      have k := ml a n b hm l r ht hU0
      refine ⟨hq ▸ k.2, fun i => by rw [dt']; exact hU _, fun i => ?_⟩
      rcases i with _ | i
      · simpa using k.1
      · simpa using hV i
    cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hs <;> subst hs
    · exact right 0 2 true .B rfl (by simp) hT (by omega)
    · exact left 1 4 false .C rfl (by simp) hT
    · refine right 2 4 true .C rfl (by simp) hT ?_
      rintro ⟨_, h0⟩
      have h1 : r.headD false = false := by
        rw [← Bool.not_eq_true, ← d1]; omega
      have := (d2 r).2 (hx rfl rfl h1)
      omega
    · exact right 3 0 true .A rfl (by simp) hT (by omega)
    · exact right 4 6 false .D rfl (by simp) hT (by omega)
    · exact left 5 8 true .E rfl (by simp) hT
    · exact right 6 8 true .E rfl (by simp) hT (by omega)
    · exact right 7 10 true .F rfl (by simp) hT (by omega)
    · exact left 8 4 true .C rfl (by simp) hT
    · exact right 9 2 false .B rfl (by simp) hT (by omega)
    · exact right 11 6 true .D rfl (by simp) hT (by omega)
  · rintro l r ⟨hT, _, _⟩
    have hT' : S 2 (X l) (Y r) = true := hT
    have h := hB _ (hAC _ _ _ hT').1 _ (hAC _ _ _ hT').2
    rw [hT', X3, Y3] at h
    have a1 := dl l; have a2 := dl l.tail; have a3 := dl l.tail.tail; have a4 := dl r
    have a5 := dl l.tail.tail.tail; have a6 := dl l.tail.tail.tail.tail; have a7 := dl r.tail
    have s1 (x : List Bool) (hx : d x = 1) : ∃ t, x = true :: t := by
      have k := (d1 x).1 hx
      rcases x with _ | ⟨a, t⟩
      · simp at k
      · simp only [List.headD_cons] at k
        exact ⟨t, by rw [k]⟩
    have s0 (x : List Bool) (hx : d x = 0) : ∃ t, x = false :: t := by
      rcases x with _ | ⟨_ | _, t⟩
      · have := (d2 []).2 (by simp); omega
      · exact ⟨t, rfl⟩
      · have := dt t; omega
    rcases h with h | ⟨hp, hw⟩
    · simp at h
    · refine ⟨fun r0 r1 => ?_, fun r0 => ?_⟩
      · have b1 : d r ≠ 1 := fun k => by rw [(d1 r).1 k] at r0; simp at r0
        have b2 : d r ≠ 2 := fun k => (d2 r).1 k r1
        have hp2 : X l = 120 ∧ Y r / 3 % 3 = 1 := by omega
        rw [hX, hY] at hp2
        obtain ⟨t1, rfl⟩ := s0 l (by omega)
        obtain ⟨t2, rfl⟩ := s0 r (by omega)
        simp only [List.tail_cons] at hp2 a2 a3 a5 a6 a7
        obtain ⟨t3, rfl⟩ := s1 t1 (by omega)
        obtain ⟨t4, rfl⟩ := s1 t2 (by omega)
        simp only [List.tail_cons] at hp2 a3 a5 a6
        obtain ⟨t5, rfl⟩ := s1 t3 (by omega)
        simp only [List.tail_cons] at hp2 a5 a6
        obtain ⟨t6, rfl⟩ := s1 t5 (by omega)
        simp only [List.tail_cons] at hp2 a6
        obtain ⟨t7, rfl⟩ := s1 t6 (by omega)
        exact ⟨⟨t7, rfl⟩, t4, rfl⟩
      · have b2 : d r = 2 := (d2 r).2 r0
        by_cases k : d l = 1
        · exact Or.inl ((d1 l).1 k)
        · have w : X l % 27 = 12 := by omega
          rw [hX] at w
          right
          obtain ⟨t1, rfl⟩ := s0 l (by omega)
          simp only [List.tail_cons] at w a2 a3 a5 a6
          obtain ⟨t3, rfl⟩ := s1 t1 (by omega)
          simp only [List.tail_cons] at w a3 a5 a6
          obtain ⟨t5, rfl⟩ := s1 t3 (by omega)
          exact ⟨t5, rfl⟩

/-- `true` when the block of 1s at the front of the list has odd length. -/
theorem parity_exists : ∃ p : List Bool → Bool, p [] = false ∧ (∀ r, p (false :: r) = false) ∧
    (∀ r, p (true :: r) = !p r) :=
  ⟨fun r => List.rec false (fun b _ ih => b && !ih) r, rfl, fun _ => rfl, fun _ => rfl⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb6_2e20.main := by
  intro h1 h2
  obtain ⟨I, i0, istep, iB⟩ := window_invariant
  obtain ⟨p, p0, pf, pt⟩ := parity_exists
  -- B never stands on 0 with 0 on its right and a 1 further right
  have ex (n : ℕ) (l r : List Bool) (hr : run n = some ⟨.B, l, false, r⟩) (hI : I ⟨.B, l, false, r⟩)
      (r0 : r.headD false = false) : true ∉ r := by
    intro r1
    obtain ⟨⟨t, rfl⟩, u, rfl⟩ := (iB l r hI).1 r0 r1
    obtain ⟨v, rfl, hv⟩ := h2 n t u hr
    exact h1 n v u hr hv
  obtain ⟨W, hW⟩ : ∃ W : List Bool → Prop, ∀ l, W l ↔ l.headD false = true ∨ ∃ t, l = false :: true :: true :: t :=
    ⟨_, fun _ => Iff.rfl⟩
  have pe (r : List Bool) : p (r.headD false :: r.tail) = p r := by
    cases r with
    | nil => simp [p0, pf]
    | cons a t => rfl
  have inv (n : ℕ) : ∃ q l h r, run (20 + n) = some ⟨q, l, h, r⟩ ∧ I ⟨q, l, h, r⟩ ∧
      (q = .A → h = true → l.headD false = true) ∧
      (q = .C → (h = true ∧ W l) ∨ (p r = false ∧ (h = false → r.headD false = true)) ∨
        (h = false ∧ true ∉ r ∧ ∃ m, l = true :: m ∧ W m) ∨ (h = true ∧ ∃ m, l = false :: true :: m ∧ W m)) ∧
      (q = .D → (p (h :: r) = false ∧ (h = false → l.headD false = true)) ∨
        (h = false ∧ true ∉ r ∧ ∃ m, l = false :: true :: m ∧ W m)) ∧
      (q = .E → h = true ∨ p r = true ∨ (∃ m, l = true :: m ∧ W m) ∨ ∃ m, l = true :: false :: true :: m ∧ W m) ∧
      (q = .F → p (h :: r) = true) := by
    induction n with
    | zero =>
      exact ⟨.B, [true, true, false, true, true, true, false], false, [], rfl, i0, by simp, by simp, by simp,
        by simp, by simp⟩
    | succ n ih =>
      obtain ⟨q, l, h, r, hr, hI, jA, jC, jD, jE, jF⟩ := ih
      have e : run (20 + (n + 1)) = step ⟨q, l, h, r⟩ := by rw [← Nat.add_assoc, run, hr]; rfl
      have hx : (⟨q, l, h, r⟩ : Cfg).q = .B → (⟨q, l, h, r⟩ : Cfg).h = false →
          (⟨q, l, h, r⟩ : Cfg).r.headD false = false → true ∉ (⟨q, l, h, r⟩ : Cfg).r := by
        rintro rfl rfl r0
        exact ex _ l r hr hI r0
      have go := fun c' (hc : step ⟨q, l, h, r⟩ = some c') => istep _ c' hI hx hc
      have hd0 : true ∉ r → r.headD false = false := by
        intro hn
        cases r with
        | nil => rfl
        | cons a t => cases a <;> simp_all
      have tl0 : true ∉ r → true ∉ r.tail := fun hn hm => hn (List.mem_of_mem_tail hm)
      cases q <;> cases h
      · exact ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, by simp, by simp, by simp⟩
      · have hl := jA rfl rfl
        exact ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, fun _ => Or.inr (Or.inl ⟨pf r, fun k => nomatch hl.symm.trans k⟩), by simp,
          by simp, by simp⟩
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, fun _ => ?_, by simp, by simp, by simp⟩
        by_cases r0 : r.headD false = true
        · exact Or.inl ⟨r0, (hW _).2 (Or.inl rfl)⟩
        · have r0 := Bool.eq_false_iff.2 r0
          have hn := ex _ l r hr hI r0
          exact Or.inr (Or.inr (Or.inl ⟨r0, tl0 hn, l, rfl, (hW l).2 ((iB l r hI).2 hn)⟩))
      · exact ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, by simp, by simp, by simp⟩
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, fun _ => ?_, by simp, by simp⟩
        rcases jC rfl with ⟨h0, _⟩ | ⟨hp, hh⟩ | ⟨_, hn, m, rfl, hm⟩ | ⟨h0, _⟩
        · simp at h0
        · exact Or.inl ⟨(pe r).trans hp, fun k => nomatch (hh rfl).symm.trans k⟩
        · exact Or.inr ⟨hd0 hn, tl0 hn, m, rfl, hm⟩
        · simp at h0
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, by simp, fun _ => ?_, by simp⟩
        rcases jC rfl with ⟨_, hw⟩ | ⟨hp, _⟩ | ⟨h0, _⟩ | ⟨_, m, rfl, hm⟩
        · rcases (hW l).1 hw with h0 | ⟨t, rfl⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inr (Or.inl ⟨true :: t, rfl, (hW _).2 (Or.inl rfl)⟩))
        · exact Or.inr (Or.inl (by rw [pt, hp]; rfl))
        · simp at h0
        · exact Or.inr (Or.inr (Or.inl ⟨m, rfl, hm⟩))
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, by simp, fun _ => ?_, by simp⟩
        rcases jD rfl with ⟨_, hh⟩ | ⟨_, _, m, rfl, hm⟩
        · exact Or.inr (Or.inr (Or.inl ⟨l, rfl, (hW l).2 (Or.inl (hh rfl))⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨m, rfl, hm⟩))
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, by simp, by simp, fun _ => ?_⟩
        rcases jD rfl with ⟨hp, _⟩ | ⟨h0, _⟩
        · rw [pt] at hp
          exact (pe r).trans (by simpa using hp)
        · simp at h0
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, fun _ => ?_, by simp, by simp, by simp⟩
        rcases jE rfl with h0 | hp | ⟨m, rfl, hm⟩ | ⟨m, rfl, hm⟩
        · simp at h0
        · exact Or.inr (Or.inl ⟨by rw [pt, hp]; rfl, by simp⟩)
        · exact Or.inl ⟨rfl, hm⟩
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, m, rfl, hm⟩))
      · exact ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, by simp, by simp, by simp⟩
      · have := jF rfl
        rw [pf] at this
        simp at this
      · refine ⟨_, _, _, _, e.trans rfl, go _ rfl, by simp, by simp, fun _ => Or.inl ⟨?_, by simp⟩, by simp, by simp⟩
        have hp := jF rfl
        rw [pt] at hp
        exact (pe r).trans (by simpa using hp)
  have late (n : ℕ) : run (20 + n) ≠ none := by
    obtain ⟨q, l, h, r, hc, _⟩ := inv n
    rw [hc]
    exact Option.some_ne_none _
  intro n hn
  have stay (k : ℕ) : run (n + k) = none := by
    induction k with
    | zero => exact hn
    | succ k ih => rw [← Nat.add_assoc, run, ih]; rfl
  exact late n (Nat.add_comm 20 n ▸ stay 20)

end OMA.R_bb6_2e20_R1
