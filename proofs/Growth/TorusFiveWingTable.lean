import TorusFiveWingPrice
namespace Torus.Pencil.Fuse.Wing
open Finset Torus.Tree Envelope
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y:ℕ}

def space (M:Map') (x y:ℕ) : Prop :=
    ∀j u:K,0<M j u→beam M j u 1≤x ∧ beam M j u 2≤y
instance (M:Map') (x y:ℕ):Decidable (space M x y):=by unfold space;infer_instance

def holes (M:Map') (x y:ℕ) (j u:K) :=
   (if x=3 ∧ beam M j u 1=0 then 1 else 0)+(if y=3 ∧ beam M j u 2=0 then 1 else 0)

def next (M:Map') (x y:ℕ) (j u:K) :=
   top (M j u) (holes M x y j u)

def need (M:Map') (x y:ℕ) (u:K) :=
   cost (next M x y 0 u) (next M x y 1 u) (next M x y 2 u)

def arrange (a b c:Letter) (s t:K) : Map':=fun j u=>
  if j=0 then form a u else if j=1 then form b (u-s) else form c (u-t)

def validAt (a b:Letter):Prop:=∀c:Letter,∀s t:K,∀x y:Fin 4,
    space (arrange a b c s t) x y→
    ∃u:K,later (kind a) (kind b) (kind c) x y ≤ need (arrange a b c s t) x y u

set_option synthInstance.maxSize 5000
instance (a b:Letter):Decidable (validAt a b):=by unfold validAt;infer_instance

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem check00 : validAt 0 0 := by decide +kernel
theorem check01 : validAt 0 1 := by decide +kernel
theorem check02 : validAt 0 2 := by decide +kernel
theorem check03 : validAt 0 3 := by decide +kernel
theorem check04 : validAt 0 4 := by decide +kernel
theorem check05 : validAt 0 5 := by decide +kernel
theorem check06 : validAt 0 6 := by decide +kernel
theorem check10 : validAt 1 0 := by decide +kernel
theorem check11 : validAt 1 1 := by decide +kernel
theorem check12 : validAt 1 2 := by decide +kernel
theorem check13 : validAt 1 3 := by decide +kernel
theorem check14 : validAt 1 4 := by decide +kernel
theorem check15 : validAt 1 5 := by decide +kernel
theorem check16 : validAt 1 6 := by decide +kernel
theorem check20 : validAt 2 0 := by decide +kernel
theorem check21 : validAt 2 1 := by decide +kernel
theorem check22 : validAt 2 2 := by decide +kernel
theorem check23 : validAt 2 3 := by decide +kernel
theorem check24 : validAt 2 4 := by decide +kernel
theorem check25 : validAt 2 5 := by decide +kernel
theorem check26 : validAt 2 6 := by decide +kernel
theorem check30 : validAt 3 0 := by decide +kernel
theorem check31 : validAt 3 1 := by decide +kernel
theorem check32 : validAt 3 2 := by decide +kernel
theorem check33 : validAt 3 3 := by decide +kernel
theorem check34 : validAt 3 4 := by decide +kernel
theorem check35 : validAt 3 5 := by decide +kernel
theorem check36 : validAt 3 6 := by decide +kernel
theorem check40 : validAt 4 0 := by decide +kernel
theorem check41 : validAt 4 1 := by decide +kernel
theorem check42 : validAt 4 2 := by decide +kernel
theorem check43 : validAt 4 3 := by decide +kernel
theorem check44 : validAt 4 4 := by decide +kernel
theorem check45 : validAt 4 5 := by decide +kernel
theorem check46 : validAt 4 6 := by decide +kernel
theorem check50 : validAt 5 0 := by decide +kernel
theorem check51 : validAt 5 1 := by decide +kernel
theorem check52 : validAt 5 2 := by decide +kernel
theorem check53 : validAt 5 3 := by decide +kernel
theorem check54 : validAt 5 4 := by decide +kernel
theorem check55 : validAt 5 5 := by decide +kernel
theorem check56 : validAt 5 6 := by decide +kernel
theorem check60 : validAt 6 0 := by decide +kernel
theorem check61 : validAt 6 1 := by decide +kernel
theorem check62 : validAt 6 2 := by decide +kernel
theorem check63 : validAt 6 3 := by decide +kernel
theorem check64 : validAt 6 4 := by decide +kernel
theorem check65 : validAt 6 5 := by decide +kernel
theorem check66 : validAt 6 6 := by decide +kernel

theorem table (a b:Letter) : validAt a b:=by
  fin_cases a <;> fin_cases b
  · exact check00
  · exact check01
  · exact check02
  · exact check03
  · exact check04
  · exact check05
  · exact check06
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15
  · exact check16
  · exact check20
  · exact check21
  · exact check22
  · exact check23
  · exact check24
  · exact check25
  · exact check26
  · exact check30
  · exact check31
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55
  · exact check56
  · exact check60
  · exact check61
  · exact check62
  · exact check63
  · exact check64
  · exact check65
  · exact check66

#print axioms table

end Torus.Pencil.Fuse.Wing
