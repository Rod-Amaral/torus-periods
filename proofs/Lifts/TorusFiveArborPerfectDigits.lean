import TorusFiveArborPerfectTree
namespace Torus.Decomposition
open Finset
open scoped Classical

variable {ι κ:Type} {E S T:Finset ι} {R A:ι→ι→Prop} {w g:ι→ℕ} {u v:ι} {k n:ℕ}

variable {α:Type} {D:Finset α} {L:α→κ→κ} {X:ι→κ}

variable {p m j:ℕ} [Fact p.Prime] {f:ι→Point}

def same (p:ℕ) (f:ι→Point) (j:ℕ) (u v:ι):Prop :=
  (p:ℤ)^j∣(f v).1-(f u).1 ∧ (p:ℤ)^j∣(f v).2-(f u).2

def look (p j:ℕ) (z:ℤ) : ZMod p := ((z/(p:ℤ)^j:ℤ):ZMod p)

def digit (p:ℕ) (f:ι→Point) (j:ℕ) (u:ι) : Plane p :=
  (look p j (f u).1,look p j (f u).2)

theorem higher {x y:ℤ} (B:(p:ℤ)^j∣y-x) : look p j x=look p j y ↔ (p:ℤ)^(j+1)∣y-x := by
  obtain ⟨b,K⟩:=B
  have P:y=x+(p:ℤ)^j*b:=by linear_combination K
  have N:(p:ℤ)^j≠0:=pow_ne_zero _ (Int.natCast_ne_zero.mpr (Fact.out:p.Prime).ne_zero)
  rw [look,look,K,P,Int.add_mul_ediv_left _ _ N,Int.cast_add,eq_comm,add_eq_left,
    ZMod.intCast_zmod_eq_zero_iff_dvd,pow_succ,Int.mul_dvd_mul_iff_left N]

theorem same.step (C:same p f j u v) : digit p f j u=digit p f j v ↔ same p f (j+1) u v :=by
  rw [digit,digit,Prod.mk.injEq,higher C.1,higher C.2]
  rfl

def Rules (p m:ℕ) (f:ι→Point) (E:Finset ι) (R:ι→ι→Prop) :=
  ∀j<m,∀S⊆E,Branch (same p f j) S → SmallRule (axisMap p) (digit p f j) S R

theorem Rules.run (D:Rules p m f E R)
    (Z:∀S⊆E,Branch (same p f m) S → Perfect R S) : Perfect R E :=by
  apply tree (same p f) _ Z
  · intro x _ y _
    simp [same]
  intro j J S L C
  exact ⟨Dir p,Plane p,inferInstance,axisMap p,digit p f j,axes p,D _ J _ L C,
    fun _ X _ Y=>(same.step (C _ X _ Y)).mp⟩

theorem Rules.finish (D:Rules p m f E R)
    (Z:∀u∈E,∀v∈E,same p f m u v → u≠v → ¬R u v) : Perfect R E :=by
  apply D.run
  intro S L C
  exact plain fun u U v V N=>Z _ (L U) _ (L V) (C u U v V) N

theorem exact_layers (D:Rules p m f E R)
    (Z:∀u∈E,∀v∈E,same p f m u v → u=v) :
    Layers R E w k ↔ Bound R E w k :=
  (D.finish fun _ U _ V H N=>False.elim (N (Z _ U _ V H))).iff

end Torus.Decomposition
