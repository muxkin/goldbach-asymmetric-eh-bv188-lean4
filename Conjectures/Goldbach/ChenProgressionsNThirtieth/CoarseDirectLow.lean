import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseData

namespace ChenCoarse

theorem directRow_helper (v : List ℕ) (q : ℕ) (w : ℤ) (low : Bool)
    (r3s : List Spline) (ker : Spline) (d : ℤ) (mfv k : ℕ)
    (hlow : decide (0 < w) = low)
    (hr3 : v.map (fun i => recip 3 i low) = r3s)
    (hker : kernel q low = ker)
    (hmf : mf v = mfv)
    (hlen : (r3s ++ [ker]).length = k)
    (hdot : dotList ((r3s ++ [ker]).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 k = d) :
    directRowCert (v, q, w) =
      mkRat w (1000 * mfv) * mkRat d (15 ^ (2 * k - 1) * fact (2 * k - 1) * precision ^ k) := by
  unfold directRowCert calcAtList
  simp only [hlow, hr3, hker, hmf, hlen, hdot]

def r3Low0 : Spline := [(0, 21, 4759329), (0, 27, -3701700), (1, 21, -216333), (1, 22, 18811), (1, 23, 16461), (1, 24, 14484), (1, 25, 12814), (1, 26, 11390), (1, 27, 142373)]
def r3Low1 : Spline := [(0, 27, 3702479), (0, 39, -2563254), (1, 27, -132232), (1, 28, 9120), (1, 29, 8208), (1, 30, 7413), (1, 31, 6717), (1, 32, 6109), (1, 33, 5568), (1, 34, 5091), (1, 35, 4667), (1, 36, 4289), (1, 37, 3950), (1, 38, 3645), (1, 39, 67455)]
def r3Low2 : Spline := [(0, 39, 2563691), (0, 51, -1960470), (1, 39, -64092), (1, 40, 3126), (1, 41, 2903), (1, 42, 2701), (1, 43, 2517), (1, 44, 2348), (1, 45, 2195), (1, 46, 2056), (1, 47, 1927), (1, 48, 1809), (1, 49, 1700), (1, 50, 1601), (1, 51, 39209)]
def r3Low3 : Spline := [(0, 51, 1960599), (0, 63, -1587151), (1, 51, -37704), (1, 52, 1423), (1, 53, 1344), (1, 54, 1270), (1, 55, 1202), (1, 56, 1140), (1, 57, 1080), (1, 58, 1025), (1, 59, 974), (1, 60, 926), (1, 61, 882), (1, 62, 838), (1, 63, 25600)]
def r3Low4 : Spline := [(0, 63, 1587203), (0, 75, -1333250), (1, 63, -24800), (1, 64, 763), (1, 65, 728), (1, 66, 696), (1, 67, 666), (1, 68, 635), (1, 69, 609), (1, 70, 584), (1, 71, 558), (1, 72, 537), (1, 73, 513), (1, 74, 494), (1, 75, 18017)]
def r3Low5 : Spline := [(0, 75, 1333274), (0, 87, -1149374), (1, 75, -17543), (1, 76, 456), (1, 77, 438), (1, 78, 421), (1, 79, 406), (1, 80, 390), (1, 81, 377), (1, 82, 363), (1, 83, 349), (1, 84, 338), (1, 85, 326), (1, 86, 314), (1, 87, 13365)]
def r3Low6 : Spline := [(0, 87, 1149387), (0, 99, -1010068), (1, 87, -13061), (1, 88, 293), (1, 89, 284), (1, 90, 275), (1, 91, 265), (1, 92, 256), (1, 93, 250), (1, 94, 240), (1, 95, 233), (1, 96, 227), (1, 97, 218), (1, 98, 214), (1, 99, 10306)]
def r3Low7 : Spline := [(0, 99, 1010075), (0, 111, -900878), (1, 99, -10101), (1, 100, 201), (1, 101, 193), (1, 102, 189), (1, 103, 183), (1, 104, 177), (1, 105, 174), (1, 106, 167), (1, 107, 164), (1, 108, 159), (1, 109, 153), (1, 110, 152), (1, 111, 8189)]

def r3Up0 : Spline := [(0, 21, 4761905), (0, 27, -3703704), (1, 21, -216450), (1, 22, 18822), (1, 23, 16468), (1, 24, 14493), (1, 25, 12821), (1, 26, 11396), (1, 27, 142450)]
def r3Up1 : Spline := [(0, 27, 3703704), (0, 39, -2564103), (1, 27, -132275), (1, 28, 9122), (1, 29, 8211), (1, 30, 7415), (1, 31, 6720), (1, 32, 6111), (1, 33, 5569), (1, 34, 5093), (1, 35, 4669), (1, 36, 4290), (1, 37, 3951), (1, 38, 3648), (1, 39, 67476)]
def r3Up2 : Spline := [(0, 39, 2564103), (0, 51, -1960785), (1, 39, -64103), (1, 40, 3128), (1, 41, 2903), (1, 42, 2701), (1, 43, 2517), (1, 44, 2349), (1, 45, 2196), (1, 46, 2055), (1, 47, 1928), (1, 48, 1809), (1, 49, 1700), (1, 50, 1602), (1, 51, 39215)]
def r3Up3 : Spline := [(0, 51, 1960785), (0, 63, -1587302), (1, 51, -37708), (1, 52, 1424), (1, 53, 1343), (1, 54, 1271), (1, 55, 1203), (1, 56, 1138), (1, 57, 1081), (1, 58, 1026), (1, 59, 973), (1, 60, 927), (1, 61, 881), (1, 62, 839), (1, 63, 25602)]
def r3Up4 : Spline := [(0, 63, 1587302), (0, 75, -1333334), (1, 63, -24802), (1, 64, 764), (1, 65, 728), (1, 66, 696), (1, 67, 665), (1, 68, 636), (1, 69, 609), (1, 70, 583), (1, 71, 559), (1, 72, 537), (1, 73, 513), (1, 74, 494), (1, 75, 18018)]
def r3Up5 : Spline := [(0, 75, 1333334), (0, 87, -1149426), (1, 75, -17544), (1, 76, 456), (1, 77, 438), (1, 78, 421), (1, 79, 406), (1, 80, 391), (1, 81, 377), (1, 82, 362), (1, 83, 350), (1, 84, 337), (1, 85, 326), (1, 86, 315), (1, 87, 13365)]
def r3Up6 : Spline := [(0, 87, 1149426), (0, 99, -1010102), (1, 87, -13062), (1, 88, 294), (1, 89, 284), (1, 90, 274), (1, 91, 265), (1, 92, 257), (1, 93, 249), (1, 94, 241), (1, 95, 233), (1, 96, 226), (1, 97, 220), (1, 98, 212), (1, 99, 10307)]
def r3Up7 : Spline := [(0, 99, 1010102), (0, 111, -900901), (1, 99, -10102), (1, 100, 202), (1, 101, 193), (1, 102, 188), (1, 103, 184), (1, 104, 177), (1, 105, 174), (1, 106, 167), (1, 107, 163), (1, 108, 160), (1, 109, 153), (1, 110, 151), (1, 111, 8190)]

theorem r3Low0_eq : recip 3 0 true = r3Low0 := by decide +kernel
theorem r3Low1_eq : recip 3 1 true = r3Low1 := by decide +kernel
theorem r3Low2_eq : recip 3 2 true = r3Low2 := by decide +kernel
theorem r3Low3_eq : recip 3 3 true = r3Low3 := by decide +kernel
theorem r3Low4_eq : recip 3 4 true = r3Low4 := by decide +kernel
theorem r3Low5_eq : recip 3 5 true = r3Low5 := by decide +kernel
theorem r3Low6_eq : recip 3 6 true = r3Low6 := by decide +kernel
theorem r3Low7_eq : recip 3 7 true = r3Low7 := by decide +kernel

theorem r3Up0_eq : recip 3 0 false = r3Up0 := by decide +kernel
theorem r3Up1_eq : recip 3 1 false = r3Up1 := by decide +kernel
theorem r3Up2_eq : recip 3 2 false = r3Up2 := by decide +kernel
theorem r3Up3_eq : recip 3 3 false = r3Up3 := by decide +kernel
theorem r3Up4_eq : recip 3 4 false = r3Up4 := by decide +kernel
theorem r3Up5_eq : recip 3 5 false = r3Up5 := by decide +kernel
theorem r3Up6_eq : recip 3 6 false = r3Up6 := by decide +kernel
theorem r3Up7_eq : recip 3 7 false = r3Up7 := by decide +kernel

def ker0Low : Spline := [(0, 10, 0), (0, 157, -1782335872), (1, 42, 144246883), (1, 43, -12824160), (1, 44, -11447500), (1, 45, -10252864), (1, 46, -9211760), (1, 47, -8300164), (1, 48, -7498902), (1, 49, -6792088), (1, 50, -6166175), (1, 51, -5610330), (1, 52, -5115156), (1, 53, -4672707), (1, 54, -4276452), (1, 55, -3920569), (1, 56, -3600003), (1, 57, -3310990), (1, 58, -3049550), (1, 59, -2812717), (1, 60, -2597753), (1, 61, -2402162), (1, 62, -2224008), (1, 63, -2061360), (1, 64, -1912785), (1, 65, -1776669), (1, 66, -1651961), (1, 67, -1537376), (1, 68, -1432118), (1, 69, -1335141), (1, 70, -1245806), (1, 71, -1163287), (1, 72, -1087188), (1, 73, -1016626), (1, 74, -951429), (1, 75, -890942), (1, 76, -834810), (1, 77, -782718), (1, 78, -734263), (1, 79, -689175), (1, 80, -647175), (1, 81, -608082), (1, 82, -571582), (1, 83, -537516), (1, 84, -501135), (1, 85, -450334), (1, 86, -401090), (1, 87, -357537), (1, 88, -318909), (1, 89, -284708), (1, 90, -254325), (1, 91, -227279), (1, 92, -203188), (1, 93, -181780), (1, 94, -162609), (1, 95, -145514), (1, 96, -130235), (1, 97, -116577), (1, 98, -104342), (1, 99, -93400), (1, 100, -83549), (1, 101, -74765), (1, 102, -66866), (1, 103, -59808), (1, 104, -53479), (1, 105, -47724), (1, 106, -42637), (1, 107, -38057), (1, 108, -33902), (1, 109, -30239), (1, 110, -26910), (1, 111, -23917), (1, 112, -21274), (1, 113, -18880), (1, 114, -16740), (1, 115, -14802), (1, 116, -13111), (1, 117, -11557), (1, 118, -10214), (1, 119, -8991), (1, 120, -7876), (1, 121, -6961), (1, 122, -6096), (1, 123, -5327), (1, 124, -4664), (1, 125, -4079), (1, 126, -3571), (1, 127, -3144), (1, 128, -2699), (1, 129, -2392), (1, 130, -2080), (1, 131, -1813), (1, 132, -1590), (1, 133, -1387), (1, 134, -1206), (1, 135, -1053), (1, 136, -942), (1, 137, -767), (1, 138, -703), (1, 139, -621), (1, 140, -523), (1, 141, -464), (1, 142, -399), (1, 143, -354), (1, 144, -290), (1, 145, -268), (1, 146, -215), (1, 147, -194), (1, 148, -181), (1, 149, -142), (1, 150, -121), (1, 151, -109), (1, 152, -100), (1, 153, -80), (1, 154, -69), (1, 155, -69), (1, 156, -41), (1, 157, 110)]
theorem ker0Low_eq : kernel 0 true = ker0Low := by decide +kernel

def ker1Low : Spline := [(0, 13, 0), (0, 157, -1386025953), (1, 54, 88163248), (1, 55, -6187592), (1, 56, -5659449), (1, 57, -5187341), (1, 58, -4763962), (1, 59, -4383408), (1, 60, -4040267), (1, 61, -3730212), (1, 62, -3449387), (1, 63, -3194488), (1, 64, -2962517), (1, 65, -2751191), (1, 66, -2558172), (1, 67, -2381606), (1, 68, -2219835), (1, 69, -2071367), (1, 70, -1934904), (1, 71, -1809229), (1, 72, -1693342), (1, 73, -1586440), (1, 74, -1487607), (1, 75, -1396111), (1, 76, -1311346), (1, 77, -1232722), (1, 78, -1159682), (1, 79, -1091759), (1, 80, -1028577), (1, 81, -969659), (1, 82, -914790), (1, 83, -863530), (1, 84, -815641), (1, 85, -770894), (1, 86, -728956), (1, 87, -689756), (1, 88, -652932), (1, 89, -618458), (1, 90, -586054), (1, 91, -555595), (1, 92, -527007), (1, 93, -500088), (1, 94, -474723), (1, 95, -450889), (1, 96, -428353), (1, 97, -407171), (1, 98, -387103), (1, 99, -368222), (1, 100, -350355), (1, 101, -333449), (1, 102, -317471), (1, 103, -302340), (1, 104, -288062), (1, 105, -274477), (1, 106, -261646), (1, 107, -249453), (1, 108, -236213), (1, 109, -217325), (1, 110, -198571), (1, 111, -181529), (1, 112, -166018), (1, 113, -151883), (1, 114, -139063), (1, 115, -127328), (1, 116, -116657), (1, 117, -106888), (1, 118, -97964), (1, 119, -89837), (1, 120, -82364), (1, 121, -75553), (1, 122, -69276), (1, 123, -63556), (1, 124, -58310), (1, 125, -53491), (1, 126, -49079), (1, 127, -45023), (1, 128, -41287), (1, 129, -37873), (1, 130, -34727), (1, 131, -31847), (1, 132, -29192), (1, 133, -26758), (1, 134, -24535), (1, 135, -22443), (1, 136, -20571), (1, 137, -18818), (1, 138, -17224), (1, 139, -15749), (1, 140, -14403), (1, 141, -13159), (1, 142, -12016), (1, 143, -10951), (1, 144, -10007), (1, 145, -9125), (1, 146, -8296), (1, 147, -7569), (1, 148, -6861), (1, 149, -6263), (1, 150, -5651), (1, 151, -5155), (1, 152, -4670), (1, 153, -4224), (1, 154, -3823), (1, 155, -3444), (1, 156, -3147), (1, 157, -27945)]
theorem ker1Low_eq : kernel 1 true = ker1Low := by decide +kernel

def ker0Up : Spline := [(0, 10, 13333333334), (0, 157, -1782485758), (1, 10, -1212121212), (1, 11, 202020202), (1, 12, 155400155), (1, 13, 122100122), (1, 14, 97680098), (1, 15, 79365080), (1, 16, 65359476), (1, 17, 54466232), (1, 18, 45866299), (1, 19, 38986355), (1, 20, 33416876), (1, 21, 28860028), (1, 22, 25095678), (1, 23, 21958717), (1, 24, 19323672), (1, 25, 17094017), (1, 26, 15194681), (1, 27, 13566681), (1, 28, 12163231), (1, 29, 10946907), (1, 30, 9887529), (1, 31, 8960574), (1, 32, 8145976), (1, 33, 7427213), (1, 34, 6790595), (1, 35, 6224712), (1, 36, 5720006), (1, 37, 5268426), (1, 38, 4863163), (1, 39, 4498426), (1, 40, 4169272), (1, 41, 3871467), (1, 42, 3601365), (1, 43, 3355818), (1, 44, 3132095), (1, 45, 2927830), (1, 46, 2740946), (1, 47, 2569637), (1, 48, 2412313), (1, 49, 2267573), (1, 50, 2134187), (1, 51, 2011062), (1, 52, 1897226), (1, 53, 1791826), (1, 54, 1694090), (1, 55, 1603334), (1, 56, 1518950), (1, 57, 1440382), (1, 58, 1367143), (1, 59, 1298786), (1, 60, 1234910), (1, 61, 1175158), (1, 62, 1119197), (1, 63, 2212401), (1, 64, 3100938), (1, 65, 2776409), (1, 66, 2490302), (1, 67, 2237572), (1, 68, 2013446), (1, 69, 1814413), (1, 70, 1637260), (1, 71, 1479114), (1, 72, 1337744), (1, 73, 1211078), (1, 74, 1097464), (1, 75, 995298), (1, 76, 903345), (1, 77, 820429), (1, 78, 745543), (1, 79, 677869), (1, 80, 616583), (1, 81, 561112), (1, 82, 510648), (1, 83, 464917), (1, 84, 423333), (1, 85, 385449), (1, 86, 350978), (1, 87, 319542), (1, 88, 290868), (1, 89, 264700), (1, 90, 240735), (1, 91, 218855), (1, 92, 198879), (1, 93, 180559), (1, 94, 163812), (1, 95, 148401), (1, 96, 134355), (1, 97, 121425), (1, 98, 109570), (1, 99, 98737), (1, 100, 88715), (1, 101, 79557), (1, 102, 71219), (1, 103, 63423), (1, 104, 56327), (1, 105, 49865), (1, 106, 43982), (1, 107, 38858), (1, 108, 34290), (1, 109, 30288), (1, 110, 26768), (1, 111, 23609), (1, 112, 20895), (1, 113, 18426), (1, 114, 16300), (1, 115, 14383), (1, 116, 12705), (1, 117, 11216), (1, 118, 9882), (1, 119, 8735), (1, 120, 7680), (1, 121, 6770), (1, 122, 5976), (1, 123, 5262), (1, 124, 4623), (1, 125, 4059), (1, 126, 3575), (1, 127, 3145), (1, 128, 2733), (1, 129, 2413), (1, 130, 2093), (1, 131, 1843), (1, 132, 1622), (1, 133, 1425), (1, 134, 1207), (1, 135, 1082), (1, 136, 951), (1, 137, 795), (1, 138, 701), (1, 139, 610), (1, 140, 522), (1, 141, 473), (1, 142, 388), (1, 143, 343), (1, 144, 299), (1, 145, 266), (1, 146, 207), (1, 147, 201), (1, 148, 161), (1, 149, 151), (1, 150, 111), (1, 151, 118), (1, 152, 90), (1, 153, 79), (1, 154, 60), (1, 155, 77), (1, 156, 40), (1, 157, -159)]
theorem ker0Up_eq : kernel 0 false = ker0Up := by decide +kernel

private theorem directDot_0 : dotList (([ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 1 = (26735040213 : ℤ) := by decide +kernel
theorem directRow_0 : directRowCert ([], 0, 726) = mkRat (726) (1000) * mkRat (26735040213) (1500000000) := by
  have h := directRow_helper [] 0 (726) true [] ker0Low (26735040213) 1 1 (by decide) (rfl) ker0Low_eq (by decide) rfl directDot_0
  exact h

private theorem directDot_1 : dotList (([ker1Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 1 = (20789752476 : ℤ) := by decide +kernel
theorem directRow_1 : directRowCert ([], 1, 274) = mkRat (274) (1000) * mkRat (20789752476) (1500000000) := by
  have h := directRow_helper [] 1 (274) true [] ker1Low (20789752476) 1 1 (by decide) (rfl) ker1Low_eq (by decide) rfl directDot_1
  exact h

private theorem directDot_2 : dotList (([r3Up0, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (907433906660686252687 : ℤ) := by decide +kernel
theorem directRow_2 : directRowCert ([0], 0, -508) = mkRat (-508) (1000) * mkRat (907433906660686252687) (202500000000000000000) := by
  have h := directRow_helper [0] 0 (-508) false [r3Up0] ker0Up (907433906660686252687) 1 2 (by decide) (by simp only [List.map, r3Up0_eq]) ker0Up_eq (by decide) rfl directDot_2
  exact h

private theorem directDot_3 : dotList (([r3Up1, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (1327755611613266381981 : ℤ) := by decide +kernel
theorem directRow_3 : directRowCert ([1], 0, -709) = mkRat (-709) (1000) * mkRat (1327755611613266381981) (202500000000000000000) := by
  have h := directRow_helper [1] 0 (-709) false [r3Up1] ker0Up (1327755611613266381981) 1 2 (by decide) (by simp only [List.map, r3Up1_eq]) ker0Up_eq (by decide) rfl directDot_3
  exact h

private theorem directDot_4 : dotList (([r3Up2, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (969254782716533489045 : ℤ) := by decide +kernel
theorem directRow_4 : directRowCert ([2], 0, -597) = mkRat (-597) (1000) * mkRat (969254782716533489045) (202500000000000000000) := by
  have h := directRow_helper [2] 0 (-597) false [r3Up2] ker0Up (969254782716533489045) 1 2 (by decide) (by simp only [List.map, r3Up2_eq]) ker0Up_eq (by decide) rfl directDot_4
  exact h

private theorem directDot_5 : dotList (([r3Up3, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (765953628887854783266 : ℤ) := by decide +kernel
theorem directRow_5 : directRowCert ([3], 0, -526) = mkRat (-526) (1000) * mkRat (765953628887854783266) (202500000000000000000) := by
  have h := directRow_helper [3] 0 (-526) false [r3Up3] ker0Up (765953628887854783266) 1 2 (by decide) (by simp only [List.map, r3Up3_eq]) ker0Up_eq (by decide) rfl directDot_5
  exact h

private theorem directDot_6 : dotList (([r3Up4, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (640155055325486642780 : ℤ) := by decide +kernel
theorem directRow_6 : directRowCert ([4], 0, -474) = mkRat (-474) (1000) * mkRat (640155055325486642780) (202500000000000000000) := by
  have h := directRow_helper [4] 0 (-474) false [r3Up4] ker0Up (640155055325486642780) 1 2 (by decide) (by simp only [List.map, r3Up4_eq]) ker0Up_eq (by decide) rfl directDot_6
  exact h

private theorem directDot_7 : dotList (([r3Up5, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (568604152044461618668 : ℤ) := by decide +kernel
theorem directRow_7 : directRowCert ([5], 0, -403) = mkRat (-403) (1000) * mkRat (568604152044461618668) (202500000000000000000) := by
  have h := directRow_helper [5] 0 (-403) false [r3Up5] ker0Up (568604152044461618668) 1 2 (by decide) (by simp only [List.map, r3Up5_eq]) ker0Up_eq (by decide) rfl directDot_7
  exact h

private theorem directDot_8 : dotList (([r3Up6, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (559801576231056519728 : ℤ) := by decide +kernel
theorem directRow_8 : directRowCert ([6], 0, -291) = mkRat (-291) (1000) * mkRat (559801576231056519728) (202500000000000000000) := by
  have h := directRow_helper [6] 0 (-291) false [r3Up6] ker0Up (559801576231056519728) 1 2 (by decide) (by simp only [List.map, r3Up6_eq]) ker0Up_eq (by decide) rfl directDot_8
  exact h

private theorem directDot_9 : dotList (([r3Up7, ker0Up] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 2 = (612849880090915875545 : ℤ) := by decide +kernel
theorem directRow_9 : directRowCert ([7], 0, -218) = mkRat (-218) (1000) * mkRat (612849880090915875545) (202500000000000000000) := by
  have h := directRow_helper [7] 0 (-218) false [r3Up7] ker0Up (612849880090915875545) 1 2 (by decide) (by simp only [List.map, r3Up7_eq]) ker0Up_eq (by decide) rfl directDot_9
  exact h

private theorem directDot_10 : dotList (([r3Low0, r3Low0, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (102398682200244865312698793655196 : ℤ) := by decide +kernel
theorem directRow_10 : directRowCert ([0, 0], 0, 290) = mkRat (290) (2000) * mkRat (102398682200244865312698793655196) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 0] 0 (290) true [r3Low0, r3Low0] ker0Low (102398682200244865312698793655196) 2 3 (by decide) (by simp only [List.map, r3Low0_eq]) ker0Low_eq (by decide) rfl directDot_10
  exact h

private theorem directDot_11 : dotList (([r3Low0, r3Low1, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (149419460435618038016144284230468 : ℤ) := by decide +kernel
theorem directRow_11 : directRowCert ([0, 1], 0, 491) = mkRat (491) (1000) * mkRat (149419460435618038016144284230468) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 1] 0 (491) true [r3Low0, r3Low1] ker0Low (149419460435618038016144284230468) 1 3 (by decide) (by simp only [List.map, r3Low0_eq, r3Low1_eq]) ker0Low_eq (by decide) rfl directDot_11
  exact h

private theorem directDot_12 : dotList (([r3Low0, r3Low2, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (107600407580902975242577733601292 : ℤ) := by decide +kernel
theorem directRow_12 : directRowCert ([0, 2], 0, 379) = mkRat (379) (1000) * mkRat (107600407580902975242577733601292) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 2] 0 (379) true [r3Low0, r3Low2] ker0Low (107600407580902975242577733601292) 1 3 (by decide) (by simp only [List.map, r3Low0_eq, r3Low2_eq]) ker0Low_eq (by decide) rfl directDot_12
  exact h

private theorem directDot_13 : dotList (([r3Low0, r3Low3, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (80825281397316908748800854229698 : ℤ) := by decide +kernel
theorem directRow_13 : directRowCert ([0, 3], 0, 308) = mkRat (308) (1000) * mkRat (80825281397316908748800854229698) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 3] 0 (308) true [r3Low0, r3Low3] ker0Low (80825281397316908748800854229698) 1 3 (by decide) (by simp only [List.map, r3Low0_eq, r3Low3_eq]) ker0Low_eq (by decide) rfl directDot_13
  exact h

private theorem directDot_14 : dotList (([r3Low0, r3Low4, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (57729541323120049342446909554840 : ℤ) := by decide +kernel
theorem directRow_14 : directRowCert ([0, 4], 0, 256) = mkRat (256) (1000) * mkRat (57729541323120049342446909554840) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 4] 0 (256) true [r3Low0, r3Low4] ker0Low (57729541323120049342446909554840) 1 3 (by decide) (by simp only [List.map, r3Low0_eq, r3Low4_eq]) ker0Low_eq (by decide) rfl directDot_14
  exact h

private theorem directDot_15 : dotList (([r3Low0, r3Low5, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (29708112088382387238435862982176 : ℤ) := by decide +kernel
theorem directRow_15 : directRowCert ([0, 5], 0, 185) = mkRat (185) (1000) * mkRat (29708112088382387238435862982176) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 5] 0 (185) true [r3Low0, r3Low5] ker0Low (29708112088382387238435862982176) 1 3 (by decide) (by simp only [List.map, r3Low0_eq, r3Low5_eq]) ker0Low_eq (by decide) rfl directDot_15
  exact h

private theorem directDot_16 : dotList (([r3Low0, r3Low6, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (1730565302810152642512634331475 : ℤ) := by decide +kernel
theorem directRow_16 : directRowCert ([0, 6], 0, 17) = mkRat (17) (1000) * mkRat (1730565302810152642512634331475) (91125000000000000000000000000000) := by
  have h := directRow_helper [0, 6] 0 (17) true [r3Low0, r3Low6] ker0Low (1730565302810152642512634331475) 1 3 (by decide) (by simp only [List.map, r3Low0_eq, r3Low6_eq]) ker0Low_eq (by decide) rfl directDot_16
  exact h

private theorem directDot_17 : dotList (([r3Low1, r3Low1, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (216853449902417049862372388352151 : ℤ) := by decide +kernel
theorem directRow_17 : directRowCert ([1, 1], 0, 418) = mkRat (418) (2000) * mkRat (216853449902417049862372388352151) (91125000000000000000000000000000) := by
  have h := directRow_helper [1, 1] 0 (418) true [r3Low1, r3Low1] ker0Low (216853449902417049862372388352151) 2 3 (by decide) (by simp only [List.map, r3Low1_eq]) ker0Low_eq (by decide) rfl directDot_17
  exact h

private theorem directDot_18 : dotList (([r3Low1, r3Low2, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (152706436240842612107641283401801 : ℤ) := by decide +kernel
theorem directRow_18 : directRowCert ([1, 2], 0, 306) = mkRat (306) (1000) * mkRat (152706436240842612107641283401801) (91125000000000000000000000000000) := by
  have h := directRow_helper [1, 2] 0 (306) true [r3Low1, r3Low2] ker0Low (152706436240842612107641283401801) 1 3 (by decide) (by simp only [List.map, r3Low1_eq, r3Low2_eq]) ker0Low_eq (by decide) rfl directDot_18
  exact h

private theorem directDot_19 : dotList (([r3Low1, r3Low3, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (107710588362512423760064436768300 : ℤ) := by decide +kernel
theorem directRow_19 : directRowCert ([1, 3], 0, 235) = mkRat (235) (1000) * mkRat (107710588362512423760064436768300) (91125000000000000000000000000000) := by
  have h := directRow_helper [1, 3] 0 (235) true [r3Low1, r3Low3] ker0Low (107710588362512423760064436768300) 1 3 (by decide) (by simp only [List.map, r3Low1_eq, r3Low3_eq]) ker0Low_eq (by decide) rfl directDot_19
  exact h

private theorem directDot_20 : dotList (([r3Low1, r3Low4, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (62256203079893004127035419341487 : ℤ) := by decide +kernel
theorem directRow_20 : directRowCert ([1, 4], 0, 183) = mkRat (183) (1000) * mkRat (62256203079893004127035419341487) (91125000000000000000000000000000) := by
  have h := directRow_helper [1, 4] 0 (183) true [r3Low1, r3Low4] ker0Low (62256203079893004127035419341487) 1 3 (by decide) (by simp only [List.map, r3Low1_eq, r3Low4_eq]) ker0Low_eq (by decide) rfl directDot_20
  exact h

private theorem directDot_21 : dotList (([r3Low1, r3Low5, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (11834298958623660380970233188225 : ℤ) := by decide +kernel
theorem directRow_21 : directRowCert ([1, 5], 0, 86) = mkRat (86) (1000) * mkRat (11834298958623660380970233188225) (91125000000000000000000000000000) := by
  have h := directRow_helper [1, 5] 0 (86) true [r3Low1, r3Low5] ker0Low (11834298958623660380970233188225) 1 3 (by decide) (by simp only [List.map, r3Low1_eq, r3Low5_eq]) ker0Low_eq (by decide) rfl directDot_21
  exact h

private theorem directDot_22 : dotList (([r3Low2, r3Low2, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (99699683852606021219416183104656 : ℤ) := by decide +kernel
theorem directRow_22 : directRowCert ([2, 2], 0, 194) = mkRat (194) (2000) * mkRat (99699683852606021219416183104656) (91125000000000000000000000000000) := by
  have h := directRow_helper [2, 2] 0 (194) true [r3Low2, r3Low2] ker0Low (99699683852606021219416183104656) 2 3 (by decide) (by simp only [List.map, r3Low2_eq]) ker0Low_eq (by decide) rfl directDot_22
  exact h

private theorem directDot_23 : dotList (([r3Low2, r3Low3, ker0Low] : List Spline).foldl (fun z f => convList z f 2333 15) initPoly) 2333 15 3 = (54861570123152915439306385996553 : ℤ) := by decide +kernel
theorem directRow_23 : directRowCert ([2, 3], 0, 123) = mkRat (123) (1000) * mkRat (54861570123152915439306385996553) (91125000000000000000000000000000) := by
  have h := directRow_helper [2, 3] 0 (123) true [r3Low2, r3Low3] ker0Low (54861570123152915439306385996553) 1 3 (by decide) (by simp only [List.map, r3Low2_eq, r3Low3_eq]) ker0Low_eq (by decide) rfl directDot_23
  exact h

end ChenCoarse
