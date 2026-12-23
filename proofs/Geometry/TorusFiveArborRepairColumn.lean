import TorusFiveArborRepairGenuine
namespace Torus.Compression
open Finset Torus.Tree Torus.Digits Torus.Pencil Torus.Chain.Divide
open scoped Classical
variable {p a b k h r s d m n D:ℕ} [Fact p.Prime] {A B C:Point}
variable {ι κ:Type} {f:ι→κ→Point} {g:ι→Point} {q:κ→Point} {i j l:ι} {u v w:κ}
variable {c:ι→ℕ} {R T U V X Y:ℤ} {z:ℕ→ℤ}

namespace Repair
open Torus.Chain Torus.Pencil.Arbor.Depth Torus.Compression.Pivot Torus.Compression.Pivot.Majority Torus.Compression.Pivot.Majority.Rays
variable {W Z M Q:ℤ} {A₀ B₀ C₀:Point} {e t:ℕ} {σ:ι→κ}

namespace Column
open Torus.Compression.Pivot.Rows Torus.Compression.Pivot.Majority.Samples
variable {x y o:Fin (p^a)} {t₁ t₂:Fin (p^k)} {w:ℕ→ℤ} {ρ:Fin (p^a)→Fin (p^k)} {φ:Fin (p^a)→ZMod p}

def res (p a:ℕ) [Fact p.Prime] (b:ℕ):Fin (p^a):=
  ⟨b%p^a,Nat.mod_lt _ (Nat.pow_pos (prime p).pos)⟩

def replace (z:ℕ→ℤ) (ρ:Fin (p^a)→Fin (p^k)) (φ:Fin (p^a)→ZMod p)
    (e b:ℕ):ℤ:=
  let x:=res p a b
  z (index x (ρ x))+(p:ℤ)^(a+e)*(φ x).val

theorem read (x:Fin (p^a)):res p a x.val=x:=Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem heights (x:Fin (p^a)) (e:ℕ):
    (graph p a (replace z ρ φ e) x).2=(add p (a+(e+1)) (row z ρ x) (φ x)).2:=by
  simp only [Rows.graph,Tree.pt,replace,read,add,row,points,←add_assoc,pow_succ']
  ring

theorem original (x:ℕ):
    (x:ℤ)≡↑(index (res p a x) (ρ (res p a x))) [ZMOD (p:ℤ)^a]:=by
  rw [←Int.natCast_pow,Int.natCast_modEq_iff]
  exact (Nat.mod_modEq _ _).symm.trans (same (res p a x) (ρ (res p a x)))

theorem lip (H:Lip p z) (ρ:Fin (p^a)→Fin (p^k)) (φ:Fin (p^a)→ZMod p) (e:ℕ):
    Lip p (replace z ρ φ e):=by
  intro b i j T
  by_cases L:a≤b
  · have R:res p a i=res p a j:=Fin.ext (mod_nat.mp ((pow_dvd_pow _ L).trans T))
    simp [replace,R]
  have V:=H (((original (ρ:=ρ) j).sub (original (ρ:=ρ) i)).of_dvd
    (pow_dvd_pow _ (show b≤a by omega))|>.dvd_iff.mp T)
  dsimp only [replace]
  rw [add_sub_add_comm,←mul_sub]
  exact dvd_add V (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)

#print axioms heights
#print axioms lip

end Column

end Repair

end Torus.Compression
