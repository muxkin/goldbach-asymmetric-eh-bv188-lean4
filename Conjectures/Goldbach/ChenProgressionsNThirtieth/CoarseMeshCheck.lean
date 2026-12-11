import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseData

namespace ChenCoarse

theorem chunk0 : chunk 378 63 = true := by decide +kernel
theorem chunk1 : chunk 441 63 = true := by decide +kernel
theorem chunk2 : chunk 504 63 = true := by decide +kernel
theorem chunk3 : chunk 567 63 = true := by decide +kernel
theorem chunk4 : chunk 630 63 = true := by decide +kernel
theorem chunk5 : chunk 693 63 = true := by decide +kernel
theorem chunk6 : chunk 756 63 = true := by decide +kernel
theorem chunk7 : chunk 819 63 = true := by decide +kernel
theorem chunk8 : chunk 882 63 = true := by decide +kernel
theorem chunk9 : chunk 945 63 = true := by decide +kernel
theorem chunk10 : chunk 1008 63 = true := by decide +kernel
theorem chunk11 : chunk 1071 63 = true := by decide +kernel
theorem chunk12 : chunk 1134 63 = true := by decide +kernel
theorem chunk13 : chunk 1197 63 = true := by decide +kernel
theorem chunk14 : chunk 1260 63 = true := by decide +kernel
theorem chunk15 : chunk 1323 63 = true := by decide +kernel
theorem chunk16 : chunk 1386 63 = true := by decide +kernel
theorem chunk17 : chunk 1449 63 = true := by decide +kernel

theorem allSteps (i : ℕ) (h1 : 378 ≤ i) (h2 : i < 1512) : cellOK i = true := by
  by_cases c0 : i < 441
  · exact soundChunk 378 63 i chunk0 (by omega) (by omega)
  by_cases c1 : i < 504
  · exact soundChunk 441 63 i chunk1 (by omega) (by omega)
  by_cases c2 : i < 567
  · exact soundChunk 504 63 i chunk2 (by omega) (by omega)
  by_cases c3 : i < 630
  · exact soundChunk 567 63 i chunk3 (by omega) (by omega)
  by_cases c4 : i < 693
  · exact soundChunk 630 63 i chunk4 (by omega) (by omega)
  by_cases c5 : i < 756
  · exact soundChunk 693 63 i chunk5 (by omega) (by omega)
  by_cases c6 : i < 819
  · exact soundChunk 756 63 i chunk6 (by omega) (by omega)
  by_cases c7 : i < 882
  · exact soundChunk 819 63 i chunk7 (by omega) (by omega)
  by_cases c8 : i < 945
  · exact soundChunk 882 63 i chunk8 (by omega) (by omega)
  by_cases c9 : i < 1008
  · exact soundChunk 945 63 i chunk9 (by omega) (by omega)
  by_cases c10 : i < 1071
  · exact soundChunk 1008 63 i chunk10 (by omega) (by omega)
  by_cases c11 : i < 1134
  · exact soundChunk 1071 63 i chunk11 (by omega) (by omega)
  by_cases c12 : i < 1197
  · exact soundChunk 1134 63 i chunk12 (by omega) (by omega)
  by_cases c13 : i < 1260
  · exact soundChunk 1197 63 i chunk13 (by omega) (by omega)
  by_cases c14 : i < 1323
  · exact soundChunk 1260 63 i chunk14 (by omega) (by omega)
  by_cases c15 : i < 1386
  · exact soundChunk 1323 63 i chunk15 (by omega) (by omega)
  by_cases c16 : i < 1449
  · exact soundChunk 1386 63 i chunk16 (by omega) (by omega)
  exact soundChunk 1449 63 i chunk17 (by omega) (by omega)

theorem curvChunk0 : curvChunk 378 63 = true := by decide +kernel
theorem curvChunk1 : curvChunk 441 63 = true := by decide +kernel
theorem curvChunk2 : curvChunk 504 63 = true := by decide +kernel
theorem curvChunk3 : curvChunk 567 63 = true := by decide +kernel
theorem curvChunk4 : curvChunk 630 63 = true := by decide +kernel
theorem curvChunk5 : curvChunk 693 63 = true := by decide +kernel
theorem curvChunk6 : curvChunk 756 63 = true := by decide +kernel
theorem curvChunk7 : curvChunk 819 63 = true := by decide +kernel
theorem curvChunk8 : curvChunk 882 63 = true := by decide +kernel
theorem curvChunk9 : curvChunk 945 63 = true := by decide +kernel
theorem curvChunk10 : curvChunk 1008 63 = true := by decide +kernel
theorem curvChunk11 : curvChunk 1071 63 = true := by decide +kernel
theorem curvChunk12 : curvChunk 1134 63 = true := by decide +kernel
theorem curvChunk13 : curvChunk 1197 63 = true := by decide +kernel
theorem curvChunk14 : curvChunk 1260 63 = true := by decide +kernel
theorem curvChunk15 : curvChunk 1323 63 = true := by decide +kernel
theorem curvChunk16 : curvChunk 1386 63 = true := by decide +kernel
theorem curvChunk17 : curvChunk 1449 63 = true := by decide +kernel

theorem allCurvOK (i : ℕ) (h1 : 378 ≤ i) (h2 : i < 1512) : curvCellOK i = true := by
  by_cases c0 : i < 441
  · exact soundCurvChunk 378 63 i curvChunk0 (by omega) (by omega)
  by_cases c1 : i < 504
  · exact soundCurvChunk 441 63 i curvChunk1 (by omega) (by omega)
  by_cases c2 : i < 567
  · exact soundCurvChunk 504 63 i curvChunk2 (by omega) (by omega)
  by_cases c3 : i < 630
  · exact soundCurvChunk 567 63 i curvChunk3 (by omega) (by omega)
  by_cases c4 : i < 693
  · exact soundCurvChunk 630 63 i curvChunk4 (by omega) (by omega)
  by_cases c5 : i < 756
  · exact soundCurvChunk 693 63 i curvChunk5 (by omega) (by omega)
  by_cases c6 : i < 819
  · exact soundCurvChunk 756 63 i curvChunk6 (by omega) (by omega)
  by_cases c7 : i < 882
  · exact soundCurvChunk 819 63 i curvChunk7 (by omega) (by omega)
  by_cases c8 : i < 945
  · exact soundCurvChunk 882 63 i curvChunk8 (by omega) (by omega)
  by_cases c9 : i < 1008
  · exact soundCurvChunk 945 63 i curvChunk9 (by omega) (by omega)
  by_cases c10 : i < 1071
  · exact soundCurvChunk 1008 63 i curvChunk10 (by omega) (by omega)
  by_cases c11 : i < 1134
  · exact soundCurvChunk 1071 63 i curvChunk11 (by omega) (by omega)
  by_cases c12 : i < 1197
  · exact soundCurvChunk 1134 63 i curvChunk12 (by omega) (by omega)
  by_cases c13 : i < 1260
  · exact soundCurvChunk 1197 63 i curvChunk13 (by omega) (by omega)
  by_cases c14 : i < 1323
  · exact soundCurvChunk 1260 63 i curvChunk14 (by omega) (by omega)
  by_cases c15 : i < 1386
  · exact soundCurvChunk 1323 63 i curvChunk15 (by omega) (by omega)
  by_cases c16 : i < 1449
  · exact soundCurvChunk 1386 63 i curvChunk16 (by omega) (by omega)
  exact soundCurvChunk 1449 63 i curvChunk17 (by omega) (by omega)

end ChenCoarse
