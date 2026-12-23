import TorusFiveArborOrbitRayMaximum

namespace Torus.OrbitRay
open Finset TangentProof
open scoped Classical
noncomputable section

variable {p q m n k N c : ℕ} {I:Type} {f:I→Point} {U:Finset I} {i j l:I} {g:Point→Point→ℕ}

def OnGrid (m n:ℕ) (U:Finset I) (f:I→Point):Prop:=
  ∀ i∈U,∀ j∈U,∀ l∈U,i≠j→i≠l→j≠l→¬Line m n (f i) (f j) (f l)

/-- A bound for the mass of all ordered pairs with one endpoint fixed. -/
def Law (m n c:ℕ) (g:Point→Point→ℕ):Prop:=
  ∀{I:Type} (U:Finset I) (f:I→Point), OnGrid m n U f →
    ∀i∈U, ∑ j∈U.erase i,g (f i) (f j) ≤ c

theorem OnGrid.card_le (hu:OnGrid m n U f) (hm:0<m) : U.card≤tau m n:=by
  let e := (equivFin U).symm
  have inj : Function.Injective (fun i => (e i).val) :=
    fun _ _ he => e.injective (Subtype.ext he)
  exact le_tau hm ⟨fun i=>f (e i),fun i j l ij il jl=>
    hu _ (e i).property _ (e j).property _ (e l).property (inj.ne ij) (inj.ne il) (inj.ne jl)⟩

theorem OnGrid.ray [Fact p.Prime] (hu:OnGrid (m*p) (n*p) U f)
    (co:Nat.Coprime (m*n) (p*p)) (x:XY p) (d:Option (ZMod p)):
    OnGrid m n (U.filter fun i=>ev x d (xy p (f i))=0) f:=by
  intro i hi j hj l hl ij il jl L
  obtain ⟨hi,ei⟩:=mem_filter.mp hi
  obtain ⟨hj,ej⟩:=mem_filter.mp hj
  obtain ⟨hl,el⟩:=mem_filter.mp hl
  exact hu i hi j hj l hl ij il jl ((Torus.split co _ _ _).mpr
    ⟨L,(plane_det Fact.out _ _ _).mpr (Near.three_ev d _ _ _ ei ej el)⟩)

def weigh (p:ℕ) (g:Point→Point→ℕ) (x y:Point) :=
  if xy p x=xy p y then (p+1)*g x y else g x y

theorem weigh_le [Fact p.Prime] (g:Point→Point→ℕ) (x y:Point) :
    weigh p g x y ≤ ∑ d:Option (ZMod p), if ev (xy p x) d (xy p y)=0 then g x y else 0:=by
  unfold weigh
  split_ifs with h
  · have ee (d:Option (ZMod p)) : ev (xy p x) d (xy p y) = 0 := by
      rw [h]
      cases d <;> simp [ev]
    simp [ee,Fintype.card_option,ZMod.card]
  have z:=single_le_sum (f:=fun d=> if ev (xy p x) d (xy p y)=0 then g x y else 0)
    (fun _ _=>Nat.zero_le _) (mem_univ (dir (xy p x) (xy p y)))
  simpa only [ev_van,ite_true] using z

theorem Law.lift [Fact p.Prime] (law:Law m n c g) (co:Nat.Coprime (m*n) (p*p)):
    Law (m*p) (n*p) ((p+1)*c) (weigh p g):=by
  intro I U f hu i hi
  have H (d:Option (ZMod p)):
      ∑ j∈U.erase i,(if ev (xy p (f i)) d (xy p (f j))=0 then g (f i) (f j) else 0)≤c:=by
    have ee : ev (xy p (f i)) d (xy p (f i)) = 0 := by cases d <;> simp [ev]
    have a:=law _ f (hu.ray co (xy p (f i)) d) i (mem_filter.mpr ⟨hi,ee⟩)
    rwa [←sum_filter,filter_erase]
  apply le_trans (sum_le_sum (fun j _=>weigh_le (p:=p) g (f i) (f j)))
  rw [sum_comm]
  have z:=sum_le_sum (s:=univ) (fun d _=>H d)
  rwa [sum_const,card_univ,Fintype.card_option,ZMod.card,smul_eq_mul] at z

end
end Torus.OrbitRay
