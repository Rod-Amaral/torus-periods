import TorusFiveArborPool
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

def shapes6 (n:ℕ) : List Vec :=
  match n with
  | 10 => [(0,1953,1953)]
  | 12 => [(0,3557,3557),(1779,1779,3557),(1782,1782,3557)]
  | 13 => [(1782,1798,3557),(1781,1957,1957),(1795,1795,1957),(1797,1797,1957)]
  | 14 => [(1782,1958,3557),(1795,1795,3557),(1798,1798,3557),(1797,1957,1957)]
  | 15 => [(1786,3558,3558)]
  | 18 => [(3562,3562,3562),(3559,3559,3562)]
  | _ => []

def bill6 : List (ℕ×ℕ×ℕ×ℕ) :=
  [(14,3,8,26),
   (12,5,5,26),
   (13,4,4,27),
   (15,5,8,29),
   (18,5,7,20),
   (18,3,8,30),
   (14,4,5,28),
   (10,4,4,25),
   (15,8,9,20),
   (18,3,9,23),
   (18,6,6,18)]

def rejects6 : List (Vec × ℕ × ℕ × ℕ) :=
  [((1782,1958,3557),3,8,26),
   ((1795,1795,3557),3,8,26),
   ((1798,1798,3557),3,8,26),
   ((1797,1957,1957),3,8,26),
   ((0,3557,3557),5,5,26),
   ((1779,1779,3557),5,5,26),
   ((1782,1782,3557),5,5,26),
   ((1782,1798,3557),4,4,27),
   ((1781,1957,1957),4,4,27),
   ((1795,1795,1957),4,4,27),
   ((1797,1797,1957),4,4,27),
   ((1786,3558,3558),5,8,29),
   ((3562,3562,3562),5,7,20),
   ((3559,3559,3562),5,7,20),
   ((3562,3562,3562),3,8,30),
   ((3559,3559,3562),3,8,30),
   ((1782,1958,3557),4,5,28),
   ((1795,1795,3557),4,5,28),
   ((1798,1798,3557),4,5,28),
   ((1797,1957,1957),4,5,28),
   ((0,1953,1953),4,4,25),
   ((1786,3558,3558),8,9,20),
   ((3562,3562,3562),3,9,23),
   ((3559,3559,3562),3,9,23),
   ((3562,3562,3562),6,6,18),
   ((3559,3559,3562),6,6,18),
   ((79,719,719),2,9,30),
   ((79,719,719),5,5,30),
   ((79,719,719),4,7,21)]

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 5000
set_option maxRecDepth 8192


theorem reject6_0:barred (1782,1958,3557) 3 8 26:=by decide +kernel
theorem reject6_1:barred (1795,1795,3557) 3 8 26:=by decide +kernel
theorem reject6_2:barred (1798,1798,3557) 3 8 26:=by decide +kernel
theorem reject6_3:barred (1797,1957,1957) 3 8 26:=by decide +kernel
theorem reject6_4:barred (0,3557,3557) 5 5 26:=by decide +kernel
theorem reject6_5:barred (1779,1779,3557) 5 5 26:=by decide +kernel
theorem reject6_6:barred (1782,1782,3557) 5 5 26:=by decide +kernel
theorem reject6_7:barred (1782,1798,3557) 4 4 27:=by decide +kernel
theorem reject6_8:barred (1781,1957,1957) 4 4 27:=by decide +kernel
theorem reject6_9:barred (1795,1795,1957) 4 4 27:=by decide +kernel
theorem reject6_10:barred (1797,1797,1957) 4 4 27:=by decide +kernel
theorem reject6_11:barred (1786,3558,3558) 5 8 29:=by decide +kernel
theorem reject6_12:barred (3562,3562,3562) 5 7 20:=by decide +kernel
theorem reject6_13:barred (3559,3559,3562) 5 7 20:=by decide +kernel
theorem reject6_14:barred (3562,3562,3562) 3 8 30:=by decide +kernel
theorem reject6_15:barred (3559,3559,3562) 3 8 30:=by decide +kernel
theorem reject6_16:barred (1782,1958,3557) 4 5 28:=by decide +kernel
theorem reject6_17:barred (1795,1795,3557) 4 5 28:=by decide +kernel
theorem reject6_18:barred (1798,1798,3557) 4 5 28:=by decide +kernel
theorem reject6_19:barred (1797,1957,1957) 4 5 28:=by decide +kernel
theorem reject6_20:barred (0,1953,1953) 4 4 25:=by decide +kernel
theorem reject6_21:barred (1786,3558,3558) 8 9 20:=by decide +kernel
theorem reject6_22:barred (3562,3562,3562) 3 9 23:=by decide +kernel
theorem reject6_23:barred (3559,3559,3562) 3 9 23:=by decide +kernel
theorem reject6_24:barred (3562,3562,3562) 6 6 18:=by decide +kernel
theorem reject6_25:barred (3559,3559,3562) 6 6 18:=by decide +kernel
theorem reject6_26:barred (79,719,719) 2 9 30:=by decide +kernel
theorem reject6_27:barred (79,719,719) 5 5 30:=by decide +kernel
theorem reject6_28:barred (79,719,719) 4 7 21:=by decide +kernel

theorem rejects6Sound:∀a∈rejects6,barred a.1 a.2.1 a.2.2.1 a.2.2.2:=by
  intro a A
  simp only [rejects6,List.mem_cons,List.not_mem_nil,or_false] at A
  rcases A with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reject6_0
  · exact reject6_1
  · exact reject6_2
  · exact reject6_3
  · exact reject6_4
  · exact reject6_5
  · exact reject6_6
  · exact reject6_7
  · exact reject6_8
  · exact reject6_9
  · exact reject6_10
  · exact reject6_11
  · exact reject6_12
  · exact reject6_13
  · exact reject6_14
  · exact reject6_15
  · exact reject6_16
  · exact reject6_17
  · exact reject6_18
  · exact reject6_19
  · exact reject6_20
  · exact reject6_21
  · exact reject6_22
  · exact reject6_23
  · exact reject6_24
  · exact reject6_25
  · exact reject6_26
  · exact reject6_27
  · exact reject6_28

theorem billed6:∀a∈bill6,∀v∈shapes6 a.1,(v,a.2)∈rejects6:=by decide +kernel
#print axioms rejects6Sound
#print axioms billed6

end Torus.Pencil.Fuse.Arbor
