import TorusFiveFuseRecords
namespace Torus.Pencil.Fuse.Envelope
open Finset

abbrev Letter := Fin 7
abbrev Cap := Fin 4

def form (a:Letter) (u:K) : ℕ :=
  if u=0 then
    match a.val with
    | 0 => 0
    | 1 | 3 => 1
    | 4 => 3
    | _ => 2
  else if u=1 then
    if a.val=3 ∨ a.val=5 then 1 else 0
  else if a.val=6 then 1 else 0

def kind (a:Letter) : ℕ:=min 5 a.val
def low3 (x y z:ℕ) := min x (min y z)
def high3 (x y z:ℕ) := max x (max y z)
def mid3 (x y z:ℕ) := x+y+z-low3 x y z-high3 x y z
def key (x y z:ℕ) := 100*low3 x y z+10*mid3 x y z+high3 x y z
def accept (a b c x y z:ℕ) : Bool := decide (a≤x ∧ b≤y ∧ c≤z)

def lookup (m x y z:ℕ) : Bool :=
  match m with
  | 0 => accept 0 0 0 x y z
  | 1 => accept 0 0 0 x y z
  | 2 => accept 0 0 3 x y z
  | 3 => accept 0 0 0 x y z
  | 4 => accept 3 3 3 x y z
  | 5 => accept 0 0 3 x y z
  | 11 => accept 0 0 1 x y z
  | 12 => accept 0 2 3 x y z
  | 13 => accept 0 1 1 x y z
  | 15 => accept 0 2 3 x y z
  | 22 => accept 0 2 3 x y z
  | 23 => accept 2 2 3 x y z
  | 25 => accept 2 2 3 x y z
  | 33 => accept 1 1 1 x y z
  | 35 => accept 2 2 3 x y z
  | 55 => accept 2 2 3 x y z
  | 111 => accept 0 0 2 x y z || accept 1 1 1 x y z
  | 112 => accept 0 3 3 x y z || accept 2 2 3 x y z
  | 113 => accept 1 1 1 x y z
  | 115 => accept 1 3 3 x y z || accept 2 2 3 x y z
  | 122 => accept 2 3 3 x y z
  | 123 => accept 2 3 3 x y z
  | 125 => accept 2 3 3 x y z
  | 133 => accept 1 1 2 x y z
  | 135 => accept 2 3 3 x y z
  | 155 => accept 2 3 3 x y z
  | 222 => accept 3 3 3 x y z
  | 233 => accept 3 3 3 x y z
  | 333 => accept 1 1 2 x y z
  | 335 => accept 3 3 3 x y z
  | _ => false

def fits (a b c:Letter) (x y z:ℕ) :=
  lookup (key (kind a) (kind b) (kind c)) (low3 x y z) (mid3 x y z) (high3 x y z)

def allows (n a b c x y z:ℕ) : Bool :=
  n==0 || (a≤x && b≤y && c≤z &&
    (n==1 || (n==2 && ((a==0 && x==3)||(b==0 && y==3)||(c==0 && z==3))) ||
    (n==3 && a+b+c==0 && x+y+z==9)))

abbrev Map' := K→K→ℕ

def beam (M:Map') (i u r:K):ℕ:=M (i+1) (u+r)+M (i-1) (u-r)

def legal (M:Map') (x y z:ℕ) :=
  ∀i u:K,allows (M i u) (beam M i u 0) (beam M i u 1) (beam M i u 2) x y z=true

instance (M:Map') (x y z:ℕ) : Decidable (legal M x y z):=by unfold legal;infer_instance

def grid (a b c:Letter) (t:K) : Map':=fun i u=>
  if i=0 then form a u else if i=1 then form b u else form c (u-t)

def valid (a b:Letter):Prop:=∀c:Letter,∀t:K,∀x y z:Cap,
    legal (grid a b c t) x y z→fits a b c x y z=true

set_option synthInstance.maxSize 5000
instance (a b:Letter) : Decidable (valid a b):=by unfold valid;infer_instance

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem v00 : valid 0 0 := by decide +kernel
theorem v01 : valid 0 1 := by decide +kernel
theorem v02 : valid 0 2 := by decide +kernel
theorem v03 : valid 0 3 := by decide +kernel
theorem v04 : valid 0 4 := by decide +kernel
theorem v05 : valid 0 5 := by decide +kernel
theorem v06 : valid 0 6 := by decide +kernel
theorem v10 : valid 1 0 := by decide +kernel
theorem v11 : valid 1 1 := by decide +kernel
theorem v12 : valid 1 2 := by decide +kernel
theorem v13 : valid 1 3 := by decide +kernel
theorem v14 : valid 1 4 := by decide +kernel
theorem v15 : valid 1 5 := by decide +kernel
theorem v16 : valid 1 6 := by decide +kernel
theorem v20 : valid 2 0 := by decide +kernel
theorem v21 : valid 2 1 := by decide +kernel
theorem v22 : valid 2 2 := by decide +kernel
theorem v23 : valid 2 3 := by decide +kernel
theorem v24 : valid 2 4 := by decide +kernel
theorem v25 : valid 2 5 := by decide +kernel
theorem v26 : valid 2 6 := by decide +kernel
theorem v30 : valid 3 0 := by decide +kernel
theorem v31 : valid 3 1 := by decide +kernel
theorem v32 : valid 3 2 := by decide +kernel
theorem v33 : valid 3 3 := by decide +kernel
theorem v34 : valid 3 4 := by decide +kernel
theorem v35 : valid 3 5 := by decide +kernel
theorem v36 : valid 3 6 := by decide +kernel
theorem v40 : valid 4 0 := by decide +kernel
theorem v41 : valid 4 1 := by decide +kernel
theorem v42 : valid 4 2 := by decide +kernel
theorem v43 : valid 4 3 := by decide +kernel
theorem v44 : valid 4 4 := by decide +kernel
theorem v45 : valid 4 5 := by decide +kernel
theorem v46 : valid 4 6 := by decide +kernel
theorem v50 : valid 5 0 := by decide +kernel
theorem v51 : valid 5 1 := by decide +kernel
theorem v52 : valid 5 2 := by decide +kernel
theorem v53 : valid 5 3 := by decide +kernel
theorem v54 : valid 5 4 := by decide +kernel
theorem v55 : valid 5 5 := by decide +kernel
theorem v56 : valid 5 6 := by decide +kernel
theorem v60 : valid 6 0 := by decide +kernel
theorem v61 : valid 6 1 := by decide +kernel
theorem v62 : valid 6 2 := by decide +kernel
theorem v63 : valid 6 3 := by decide +kernel
theorem v64 : valid 6 4 := by decide +kernel
theorem v65 : valid 6 5 := by decide +kernel
theorem v66 : valid 6 6 := by decide +kernel

theorem table (a b:Letter) : valid a b:=by
  fin_cases a <;> fin_cases b
  · exact v00
  · exact v01
  · exact v02
  · exact v03
  · exact v04
  · exact v05
  · exact v06
  · exact v10
  · exact v11
  · exact v12
  · exact v13
  · exact v14
  · exact v15
  · exact v16
  · exact v20
  · exact v21
  · exact v22
  · exact v23
  · exact v24
  · exact v25
  · exact v26
  · exact v30
  · exact v31
  · exact v32
  · exact v33
  · exact v34
  · exact v35
  · exact v36
  · exact v40
  · exact v41
  · exact v42
  · exact v43
  · exact v44
  · exact v45
  · exact v46
  · exact v50
  · exact v51
  · exact v52
  · exact v53
  · exact v54
  · exact v55
  · exact v56
  · exact v60
  · exact v61
  · exact v62
  · exact v63
  · exact v64
  · exact v65
  · exact v66

#print axioms table

end Torus.Pencil.Fuse.Envelope
