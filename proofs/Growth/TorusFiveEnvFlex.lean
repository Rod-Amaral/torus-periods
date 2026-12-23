import TorusFiveEnvEligible
namespace Torus.Pencil.Fuse.Envelope
open Finset

variable {i j k v w r:K} {a b c:Letter} {M:Map'} {C:K→ℕ}

open Torus.Tree
variable {p q:ℤ} {z:ℕ→ℤ} {h l m u t:K} {x y:ℕ}

def flex (m x y z:ℕ) : Bool:=
  if m=23 then accept 0 2 3 x y z
  else if m=33 then accept 0 2 3 x y z || accept 1 1 1 x y z
  else if m=113 then accept 0 3 3 x y z || accept 1 1 1 x y z
  else if m=223 then accept 3 3 3 x y z
  else lookup m x y z

def top (n f:ℕ) := basic n+alt n f
def bottom (n:ℕ) := if n=3 ∨ n=5 then n-1 else n
def pick (n:ℕ) (b:Bool) := if b then n else bottom n

theorem picks (n f a:ℕ) (H:Eligible n f a) (N:n≤3) :
    ∃b:Bool,pick (top n f) b=a:=by
  simp only [Eligible,alt,basic] at H
  simp only [Bool.exists_bool,pick,top,alt,bottom,basic,Bool.false_eq_true,↓reduceIte]
  split_ifs at * <;> omega

abbrev Type6:=Fin 6

def variants (a b c x y z:ℕ) : Prop:=
    ∃u v w:Bool,lookup (key (pick a u) (pick b v) (pick c w)) x y z=true
instance (a b c x y z:ℕ):Decidable (variants a b c x y z):=by unfold variants;infer_instance

set_option synthInstance.maxSize 5000
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
theorem pareto : ∀a b c:Type6,∀x y z:Cap,x.val≤y.val→y.val≤z.val→
    (flex (key a b c) x y z=true ↔ variants a b c x y z):=by decide +kernel

#print axioms pareto

end Torus.Pencil.Fuse.Envelope
