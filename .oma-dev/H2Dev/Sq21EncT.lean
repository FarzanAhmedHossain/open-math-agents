import H2Dev.Sq21Coords

namespace Sq21.EncT
open Sq21

def hevA (a B : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0, 1)
  | c :: p => (c * ((hevA a B p).2 * B) + a * (hevA a B p).1, (hevA a B p).2 * B)

def posI : List ℤ → List ℤ
  | [] => []
  | c :: p => (if c < 0 then 0 else c) :: posI p

def negI : List ℤ → List ℤ
  | [] => []
  | c :: p => (if c < 0 then -c else 0) :: negI p

def B300Z : ℤ := 10 ^ 300

set_option profiler true in
theorem t1 : 0 < hev mloN B300 Dn := by decide +kernel

set_option profiler true in
theorem t2 : 0 < (hevA mloN B300Z Dn).1 := by decide +kernel

set_option profiler true in
theorem t3 : 0 < (hevA mloN B300Z (posI Dn)).1 - (hevA mhiN B300Z (negI Dn)).1 := by decide +kernel

set_option profiler true in
theorem t4 : 0 < hev mloN B300 (posL Dn) - hev mhiN B300 (negL Dn) := by decide +kernel

set_option profiler true in
theorem t5 : 0 < hev mloN B300 (posI Dn) - hev mhiN B300 (negI Dn) := by decide +kernel

end Sq21.EncT
