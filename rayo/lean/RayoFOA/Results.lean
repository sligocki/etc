import RayoFOA.Proofs.Small
import RayoFOA.Proofs.Size9
import RayoFOA.Proofs.Size10
import RayoFOA.Proofs.Size11
import RayoFOA.Proofs.Size12
import RayoFOA.Proofs.Size13

/-!
# Verified `Rayo_FOA(n)` and `Mayo_FOA(n)` Results

Bottom-line kernel-checked values (sizes 3–13):

| Size `n` | `Rayo_FOA(n)` | `Mayo_FOA(n)` | Rayo Champion | Mayo Champion |
|---:|---:|---:|---|---|
| 3 | 0 | 0 | `x = 0` | `x = 0` |
| 4 | 1 | 1 | `x = S(0)` | `x = S(0)` |
| 5 | 2 | 2 | `x = S²(0)` | `x = S²(0)` |
| 6 | 3 | 3 | `x = S³(0)` | `x = S³(0)` |
| 7 | 4 | 4 | `x = S⁴(0)` | `x = S⁴(0)` |
| 8 | 5 | 5 | `x = S⁵(0)` | `x = S⁵(0)` |
| 9 | 6 | 6 | `x = S⁶(0)` | `x = S⁶(0)` |
| 10 | 7 | 7 | `x = S⁷(0)` | `x = S⁷(0)` |
| 11 | 9 | 9 | `x = S³(0) * S³(0)` | `x = S³(0) * S³(0)` |
| 12 | 12 | 14 | `x = S³(0) * S⁴(0)` | `∃y. x + 2 = y⁴` |
| 13 | 18 | 18 | `∃y. x * S²(y) = S(y³)` | `∃y. x * S²(y) = S(y³)` |
-/

namespace RayoFOA.Results

theorem rayo_3  : IsRayoFOA 3 0   := rayoAndMayoFOA_3.1
theorem mayo_3  : IsMayoFOA 3 0   := rayoAndMayoFOA_3.2

theorem rayo_4  : IsRayoFOA 4 1   := rayoAndMayoFOA_4.1
theorem mayo_4  : IsMayoFOA 4 1   := rayoAndMayoFOA_4.2

theorem rayo_5  : IsRayoFOA 5 2   := rayoAndMayoFOA_5.1
theorem mayo_5  : IsMayoFOA 5 2   := rayoAndMayoFOA_5.2

theorem rayo_6  : IsRayoFOA 6 3   := rayoAndMayoFOA_6.1
theorem mayo_6  : IsMayoFOA 6 3   := rayoAndMayoFOA_6.2

theorem rayo_7  : IsRayoFOA 7 4   := rayoAndMayoFOA_7.1
theorem mayo_7  : IsMayoFOA 7 4   := rayoAndMayoFOA_7.2

theorem rayo_8  : IsRayoFOA 8 5   := rayoAndMayoFOA_8.1
theorem mayo_8  : IsMayoFOA 8 5   := rayoAndMayoFOA_8.2

theorem rayo_9  : IsRayoFOA 9 6   := rayoAndMayoFOA_9.1
theorem mayo_9  : IsMayoFOA 9 6   := rayoAndMayoFOA_9.2

theorem rayo_10 : IsRayoFOA 10 7  := rayoAndMayoFOA_10.1
theorem mayo_10 : IsMayoFOA 10 7  := rayoAndMayoFOA_10.2

theorem rayo_11 : IsRayoFOA 11 9  := rayoAndMayoFOA_11.1
theorem mayo_11 : IsMayoFOA 11 9  := rayoAndMayoFOA_11.2

theorem rayo_12 : IsRayoFOA 12 12 := rayoAndMayoFOA_12.1
theorem mayo_12 : IsMayoFOA 12 14 := rayoAndMayoFOA_12.2

theorem rayo_13 : IsRayoFOA 13 18 := rayoAndMayoFOA_13.1
theorem mayo_13 : IsMayoFOA 13 18 := rayoAndMayoFOA_13.2

end RayoFOA.Results
