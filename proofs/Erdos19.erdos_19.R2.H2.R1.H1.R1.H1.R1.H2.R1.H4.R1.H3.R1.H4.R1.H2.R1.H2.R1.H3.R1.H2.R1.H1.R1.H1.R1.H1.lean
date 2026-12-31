import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

/-!
Per-step kernel verification of `StepsChecked` for the first prefix set of
`Erdos19.erdos_19` Branch 2144 (`H1.R1.H1`).
-/

namespace E19H1R1H1

open private StepsChecked steps coversChildren from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

private lemma all_cons_ok {α : Type} {f : α → Bool} {a : α} {l : List α}
    (ha : f a = true) (hl : l.all f = true) : (a :: l).all f = true := by
  simp [ha, hl]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_0 : coversChildren [3968,2144,2072,2054,1104,1060,580,529,322] [289,276,268,265,261,193,176,168,161,148,146,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_1 : coversChildren [3968,2144,2072,2054,1104,1060,580,545,321] [304,296,276,274,268,266,176,168,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_2 : coversChildren [3968,2144,2072,2054,1104,1060,580,545,322] [276,273,268,265,261,193,176,168,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_3 : coversChildren [3968,2144,2072,2054,1104,1060,584,515,322] [304,296,289,276,273,268,265,261,193,176,168,162,161,148,146,145,140,138,137,133] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_4 : coversChildren [3968,2144,2072,2054,1104,1060,584,517,321] [304,296,276,274,268,266,176,168,162,161,148,146,145,140,138,137,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_5 : coversChildren [3968,2144,2072,2054,1104,1060,584,517,322] [304,296,289,276,273,268,265,193,176,168,162,161,148,146,145,140,138,137,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_6 : coversChildren [3968,2144,2072,2054,1104,1060,584,517,324] [304,296,289,273,265,259,194,193,176,168,162,161,148,146,145,140,138,137,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_7 : coversChildren [3968,2144,2072,2054,1104,1060,584,529,322] [304,296,289,276,268,265,261,193,176,168,162,161,148,146,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_8 : coversChildren [3968,2144,2072,2054,1104,1060,584,529,324] [304,296,289,265,259,194,193,176,168,162,161,148,146,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_9 : coversChildren [3968,2144,2072,2054,1104,1060,584,530,321] [304,296,276,268,266,176,168,162,161,148,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_10 : coversChildren [3968,2144,2072,2054,1104,1060,584,530,322] [304,289,273,268,265,261,193,176,168,162,161,148,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_11 : coversChildren [3968,2144,2072,2054,1104,1060,584,530,324] [304,296,289,273,265,259,194,193,176,168,162,161,148,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_12 : coversChildren [3968,2144,2072,2054,1104,1060,584,532,321] [304,296,274,268,266,176,168,162,161,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_13 : coversChildren [3968,2144,2072,2054,1104,1060,584,532,322] [304,296,289,273,268,265,261,193,176,168,162,161,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_14 : coversChildren [3968,2144,2072,2054,1104,1060,584,532,324] [304,296,289,274,273,266,265,259,194,193,176,168,162,161,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_15 : coversChildren [3968,2144,2072,2054,1104,1060,584,545,322] [304,296,276,273,268,265,261,193,176,168,162,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_16 : coversChildren [3968,2144,2072,2054,1104,1060,584,545,324] [304,296,274,273,266,265,259,194,193,176,168,162,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_17 : coversChildren [3968,2144,2072,2054,1104,1060,584,546,324] [304,296,289,274,273,266,265,259,194,193,176,168,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_18 : coversChildren [3968,2144,2072,2054,1104,1060,1033,584,322] [304,296,289,276,273,268,261,193,176,168,162,161,148,146,145,140,138,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_19 : coversChildren [3968,2144,2072,2054,1104,1060,1034,584,322] [296,289,276,273,265,261,193,176,168,162,161,148,146,145,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_20 : coversChildren [3968,2144,2072,2054,1104,1060,530,517] [273,268,266,265,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_21 : coversChildren [3968,2144,2072,2054,1104,1060,530,521] [273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_22 : coversChildren [3968,2144,2072,2054,1104,1060,532,274] [265,261,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_23 : coversChildren [3968,2144,2072,2054,1104,1060,532,521] [274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_24 : coversChildren [3968,2144,2072,2054,1104,1060,577,274] [265,261,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_25 : coversChildren [3968,2144,2072,2054,1104,1060,577,276] [265,259,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_26 : coversChildren [3968,2144,2072,2054,1104,1060,577,522] [289,276,274,273,268,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_27 : coversChildren [3968,2144,2072,2054,1104,1060,577,524] [289,276,274,273,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_28 : coversChildren [3968,2144,2072,2054,1104,1060,577,530] [289,276,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_29 : coversChildren [3968,2144,2072,2054,1104,1060,577,532] [289,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_30 : coversChildren [3968,2144,2072,2054,1104,1060,578,273] [268,266,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_31 : coversChildren [3968,2144,2072,2054,1104,1060,578,274] [265,261,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_32 : coversChildren [3968,2144,2072,2054,1104,1060,578,276] [265,259,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_33 : coversChildren [3968,2144,2072,2054,1104,1060,578,289] [276,274,268,266,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_34 : coversChildren [3968,2144,2072,2054,1104,1060,578,321] [276,274,268,266,168,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_35 : coversChildren [3968,2144,2072,2054,1104,1060,578,517] [321,296,289,276,274,273,268,266,265,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_36 : coversChildren [3968,2144,2072,2054,1104,1060,578,521] [321,296,289,276,274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_37 : coversChildren [3968,2144,2072,2054,1104,1060,578,524] [321,296,289,273] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_38 : coversChildren [3968,2144,2072,2054,1104,1060,578,529] [321,296,289,276,274,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_39 : coversChildren [3968,2144,2072,2054,1104,1060,578,532] [321,296,289,273,265] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_40 : coversChildren [3968,2144,2072,2054,1104,1060,578,545] [321,296,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_41 : coversChildren [3968,2144,2072,2054,1104,1060,578,552] [321,276,274,273] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_42 : coversChildren [3968,2144,2072,2054,1104,1060,580,273] [268,266,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_43 : coversChildren [3968,2144,2072,2054,1104,1060,580,274] [265,261,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_44 : coversChildren [3968,2144,2072,2054,1104,1060,580,276] [265,259,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_45 : coversChildren [3968,2144,2072,2054,1104,1060,580,289] [276,274,268,266,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_46 : coversChildren [3968,2144,2072,2054,1104,1060,580,296] [276,274,273,261,259,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_47 : coversChildren [3968,2144,2072,2054,1104,1060,580,321] [296,276,274,268,266,176,168,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_48 : coversChildren [3968,2144,2072,2054,1104,1060,580,322] [289,276,273,268,265,261,193,176,168,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_49 : coversChildren [3968,2144,2072,2054,1104,1060,580,515] [322,321,304,296,289,276,274,273,268,266,265,261] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_50 : coversChildren [3968,2144,2072,2054,1104,1060,580,521] [322,321,304,296,289,276,274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_51 : coversChildren [3968,2144,2072,2054,1104,1060,580,529] [322,321,304,296,289,276,274,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_52 : coversChildren [3968,2144,2072,2054,1104,1060,580,545] [322,321,304,296,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_53 : coversChildren [3968,2144,2072,2054,1104,1060,580,552] [321,276,274,273,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_54 : coversChildren [3968,2144,2072,2054,1104,1060,580,560] [321,276,274,273,266,265] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_55 : coversChildren [3968,2144,2072,2054,1104,1060,584,273] [268,266,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_56 : coversChildren [3968,2144,2072,2054,1104,1060,584,274] [265,261,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_57 : coversChildren [3968,2144,2072,2054,1104,1060,584,276] [265,259,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_58 : coversChildren [3968,2144,2072,2054,1104,1060,584,289] [276,274,268,266,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_59 : coversChildren [3968,2144,2072,2054,1104,1060,584,296] [276,274,273,261,259,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_60 : coversChildren [3968,2144,2072,2054,1104,1060,584,304] [265,261,259,168,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_61 : coversChildren [3968,2144,2072,2054,1104,1060,584,321] [304,296,276,274,268,266,176,168,162,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_62 : coversChildren [3968,2144,2072,2054,1104,1060,584,322] [304,296,289,276,273,268,265,261,193,176,168,162,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_63 : coversChildren [3968,2144,2072,2054,1104,1060,584,324] [304,296,289,273,265,259,194,193,176,168,162,161,148,146,145,140,138,137,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_64 : coversChildren [3968,2144,2072,2054,1104,1060,584,515] [324,322,321,304,296,290,289,276,274,273,268,266,265,261] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_65 : coversChildren [3968,2144,2072,2054,1104,1060,584,517] [324,322,321,304,296,290,289,276,274,273,268,266,265,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_66 : coversChildren [3968,2144,2072,2054,1104,1060,584,529] [324,322,321,304,296,290,289,276,274,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_67 : coversChildren [3968,2144,2072,2054,1104,1060,584,530] [324,322,321,304,296,290,289,276,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_68 : coversChildren [3968,2144,2072,2054,1104,1060,584,532] [324,322,321,304,296,290,289,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_69 : coversChildren [3968,2144,2072,2054,1104,1060,584,545] [324,322,321,304,296,290,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_70 : coversChildren [3968,2144,2072,2054,1104,1060,584,546] [324,321,276,274,273] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_71 : coversChildren [3968,2144,2072,2054,1104,1060,1033,545] [530,522,274,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_72 : coversChildren [3968,2144,2072,2054,1104,1060,1033,546] [529,524,517,289,274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_73 : coversChildren [3968,2144,2072,2054,1104,1060,1033,552] [532,530,529,515,290,289,276,274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_74 : coversChildren [3968,2144,2072,2054,1104,1060,1033,560] [524,522,515,296,290,289,268,266,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_75 : coversChildren [3968,2144,2072,2054,1104,1060,1033,578] [560,552,545,532,529,524,517,321,304,296,290,289,276,274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_76 : coversChildren [3968,2144,2072,2054,1104,1060,1033,584] [546,545,532,530,517,515,324,322,321,304,296,290,289,276,274,273,268,266,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_77 : coversChildren [3968,2144,2072,2054,1104,1060,1034,578] [552,545,321,296,289] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_78 : coversChildren [3968,2144,2072,2054,1104,1060,1034,584] [546,545,532,529,517,324,322,321,304,290,289,276,273,261] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_79 : coversChildren [3968,2144,2072,1104,584,324,274] [194,193,176,168,164,162,161,148,145,140,138,137,134,133,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_80 : coversChildren [3968,2144,2072,2054,1104,1060,529] [522,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_81 : coversChildren [3968,2144,2072,2054,1104,1060,530] [521,517,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_82 : coversChildren [3968,2144,2072,2054,1104,1060,532] [521,274,273,266,265] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_83 : coversChildren [3968,2144,2072,2054,1104,1060,577] [532,530,524,522,289,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_84 : coversChildren [3968,2144,2072,2054,1104,1060,578] [552,545,532,529,524,521,517,321,296,289,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_85 : coversChildren [3968,2144,2072,2054,1104,1060,580] [560,552,545,529,521,515,322,321,304,296,289,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_86 : coversChildren [3968,2144,2072,2054,1104,1060,584] [546,545,532,530,529,517,515,324,322,321,304,296,290,289,276,274,273,268,266,265,261,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_87 : coversChildren [3968,2144,2072,2054,1104,1060,1033] [584,578,560,552,546,545,524,522,515] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_88 : coversChildren [3968,2144,2072,2054,1104,1060,1034] [584,578,577] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_89 : coversChildren [3968,2144,2072,1104,584,324] [274,259,194,176,164,162,148,146,134,131] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_90 : coversChildren [3968,2144,2072,2054,1104,1060] [1034,1033,584,580,578,577,532,530,529,522,521] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_91 : coversChildren [3968,2144,1104,524,259] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_92 : coversChildren [3968,2144,1104,524,266] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_93 : coversChildren [3968,2144,1104,552,262] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_94 : coversChildren [3968,2144,1104,552,276] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_95 : coversChildren [3968,2144,1104,552,280] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_96 : coversChildren [3968,2144,1104,560,268] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_97 : coversChildren [3968,2144,1104,584,262] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_98 : coversChildren [3968,2144,1104,584,292] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_99 : coversChildren [3968,2144,1104,584,304] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_100 : coversChildren [3968,2144,1104,584,324] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_101 : coversChildren [3968,2144,2072,1030,517] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_102 : coversChildren [3968,2144,2072,1092,515] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_103 : coversChildren [3968,2144,2072,1092,518] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_104 : coversChildren [3968,2144,2072,1092,530] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_105 : coversChildren [3968,2144,2072,1092,532] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_106 : coversChildren [3968,2144,2072,1092,546] [276] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_107 : coversChildren [3968,2144,2072,1092,548] [276] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_108 : coversChildren [3968,2144,2072,1092,578] [276] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_109 : coversChildren [3968,2144,2072,1092,1027] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_110 : coversChildren [3968,2144,2072,1092,1042] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_111 : coversChildren [3968,2144,2072,1104,518] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_112 : coversChildren [3968,2144,2072,1104,548] [266] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_113 : coversChildren [3968,2144,2072,1104,552] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_114 : coversChildren [3968,2144,2072,1104,580] [276,266] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_115 : coversChildren [3968,2144,2072,1104,584] [324,304,276] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_116 : coversChildren [3968,2144,2072,1104,1030] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_117 : coversChildren [3968,2144,2072,1104,1060] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_118 : coversChildren [3968,2144,2072,1104,1064] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_119 : coversChildren [3968,2144,2072,2054,1089] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_120 : coversChildren [3968,2144,2072,2054,1104] [1060] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_121 : coversChildren [3968,2144,1048,518] [] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_122 : coversChildren [3968,2144,1104,524] [266,259] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_123 : coversChildren [3968,2144,1104,552] [280,276,262] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_124 : coversChildren [3968,2144,1104,560] [268] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_125 : coversChildren [3968,2144,1104,584] [324,304,292,262] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_126 : coversChildren [3968,2144,2072,1030] [517] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_127 : coversChildren [3968,2144,2072,1092] [1042,1027,578,548,546,532,530,518,515] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_128 : coversChildren [3968,2144,2072,1104] [1064,1060,1030,584,580,552,548,518] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_129 : coversChildren [3968,2144,2072,2054] [1104,1089] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_130 : coversChildren [3968,2144,1048] [518] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_131 : coversChildren [3968,2144,1104] [584,560,552,524] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_132 : coversChildren [3968,2144,2072] [2054,1104,1092,1030] = true := rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem st_133 : coversChildren [3968,2144] [2072,1104,1048] = true := rfl

private theorem steps_ok : StepsChecked := by
  change steps.all (fun s => coversChildren s.1 s.2) = true
  unfold steps
  exact all_cons_ok st_0 (all_cons_ok st_1 (all_cons_ok st_2 (all_cons_ok st_3 (all_cons_ok st_4 (all_cons_ok st_5 (all_cons_ok st_6 (all_cons_ok st_7 (all_cons_ok st_8 (all_cons_ok st_9 (all_cons_ok st_10 (all_cons_ok st_11 (all_cons_ok st_12 (all_cons_ok st_13 (all_cons_ok st_14 (all_cons_ok st_15 (all_cons_ok st_16 (all_cons_ok st_17 (all_cons_ok st_18 (all_cons_ok st_19 (all_cons_ok st_20 (all_cons_ok st_21 (all_cons_ok st_22 (all_cons_ok st_23 (all_cons_ok st_24 (all_cons_ok st_25 (all_cons_ok st_26 (all_cons_ok st_27 (all_cons_ok st_28 (all_cons_ok st_29 (all_cons_ok st_30 (all_cons_ok st_31 (all_cons_ok st_32 (all_cons_ok st_33 (all_cons_ok st_34 (all_cons_ok st_35 (all_cons_ok st_36 (all_cons_ok st_37 (all_cons_ok st_38 (all_cons_ok st_39 (all_cons_ok st_40 (all_cons_ok st_41 (all_cons_ok st_42 (all_cons_ok st_43 (all_cons_ok st_44 (all_cons_ok st_45 (all_cons_ok st_46 (all_cons_ok st_47 (all_cons_ok st_48 (all_cons_ok st_49 (all_cons_ok st_50 (all_cons_ok st_51 (all_cons_ok st_52 (all_cons_ok st_53 (all_cons_ok st_54 (all_cons_ok st_55 (all_cons_ok st_56 (all_cons_ok st_57 (all_cons_ok st_58 (all_cons_ok st_59 (all_cons_ok st_60 (all_cons_ok st_61 (all_cons_ok st_62 (all_cons_ok st_63 (all_cons_ok st_64 (all_cons_ok st_65 (all_cons_ok st_66 (all_cons_ok st_67 (all_cons_ok st_68 (all_cons_ok st_69 (all_cons_ok st_70 (all_cons_ok st_71 (all_cons_ok st_72 (all_cons_ok st_73 (all_cons_ok st_74 (all_cons_ok st_75 (all_cons_ok st_76 (all_cons_ok st_77 (all_cons_ok st_78 (all_cons_ok st_79 (all_cons_ok st_80 (all_cons_ok st_81 (all_cons_ok st_82 (all_cons_ok st_83 (all_cons_ok st_84 (all_cons_ok st_85 (all_cons_ok st_86 (all_cons_ok st_87 (all_cons_ok st_88 (all_cons_ok st_89 (all_cons_ok st_90 (all_cons_ok st_91 (all_cons_ok st_92 (all_cons_ok st_93 (all_cons_ok st_94 (all_cons_ok st_95 (all_cons_ok st_96 (all_cons_ok st_97 (all_cons_ok st_98 (all_cons_ok st_99 (all_cons_ok st_100 (all_cons_ok st_101 (all_cons_ok st_102 (all_cons_ok st_103 (all_cons_ok st_104 (all_cons_ok st_105 (all_cons_ok st_106 (all_cons_ok st_107 (all_cons_ok st_108 (all_cons_ok st_109 (all_cons_ok st_110 (all_cons_ok st_111 (all_cons_ok st_112 (all_cons_ok st_113 (all_cons_ok st_114 (all_cons_ok st_115 (all_cons_ok st_116 (all_cons_ok st_117 (all_cons_ok st_118 (all_cons_ok st_119 (all_cons_ok st_120 (all_cons_ok st_121 (all_cons_ok st_122 (all_cons_ok st_123 (all_cons_ok st_124 (all_cons_ok st_125 (all_cons_ok st_126 (all_cons_ok st_127 (all_cons_ok st_128 (all_cons_ok st_129 (all_cons_ok st_130 (all_cons_ok st_131 (all_cons_ok st_132 (all_cons_ok st_133 (rfl))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end E19H1R1H1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 :=
  E19H1R1H1.steps_ok
