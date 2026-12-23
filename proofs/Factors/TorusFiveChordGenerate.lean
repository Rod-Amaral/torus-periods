import TorusFiveChordMonitor
namespace Torus.Chord
open Polynomial Finset
open scoped Classical
variable {p a b k t n m : ℕ} [Fact p.Prime]
noncomputable section
local notation "F" => ZMod p
local notation "P" => Polynomial (ZMod p)

variable {D:Polynomial (ZMod p)} {A B U V:Fin b → Polynomial (ZMod p)}

def pack (w:Fin b→Fin a→F) : Fin b→P := fun i=>row (w i)

theorem pack_small (w:Fin b→Fin a→F) : Small (pack w) a :=
  fun i=> row_degree (w i)

theorem pack_inj {v w:Fin b→Fin a→F} (e:pack v=pack w) : v=w := by
  funext i j
  have h:row (v i)=row (w i):=congrFun e i
  rw [←row_coeff (v i) j,h,row_coeff]

theorem record_match (ha:Small A a) (hb:Small B a) (hu:Small U a) (hv:Small V a)
    (hd:D.natDegree≤4)
    (e:∀ i:Fin k,∀ j:Fin (a+4*k+b+1),
      (monitor D m A B i.val).coeff j.val=(monitor D m U V i.val).coeff j.val) :
    ∀ i:Fin k,monitor D m A B i.val=monitor D m U V i.val := by
  intro i
  ext j
  by_cases h:j<a+4*k+b+1
  · exact e i ⟨j,h⟩
  rw [coeff_eq_zero_of_natDegree_lt ((monitor_deg ha hb hd m i).trans_le (le_of_not_gt h)),
      coeff_eq_zero_of_natDegree_lt ((monitor_deg hu hv hd m i).trans_le (le_of_not_gt h))]

theorem generate (hd:D.natDegree≤4) (m:ℕ)
    (gap:(a+4*k+b+1)*k<a*b+a*b) :
    ∃A B U V:Fin b → P, Small A a ∧ Small B a ∧ Small U a ∧ Small V a ∧
      ¬(A=U ∧ B=V) ∧ ∀ i:Fin k,monitor D m A B i.val=monitor D m U V i.val := by
  let L:=Fin b→Fin a→F
  let f:L×L→Fin k→Fin (a+4*k+b+1)→F:=fun t i j=>
    (monitor D m (pack t.1) (pack t.2) i.val).coeff j.val
  have sz:Fintype.card (Fin k→Fin (a+4*k+b+1)→F)<Fintype.card (L×L) := by
    simp only [L,Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,←pow_mul,←pow_add]
    exact Nat.pow_lt_pow_right (Tree.prime p).one_lt gap
  obtain ⟨x,y,d,e⟩:=Fintype.exists_ne_map_eq_of_card_lt f sz
  refine ⟨pack x.1,pack x.2,pack y.1,pack y.2,pack_small _,pack_small _,pack_small _,
    pack_small _,fun h=>d (Prod.ext (pack_inj h.1) (pack_inj h.2)),?_⟩
  exact record_match (pack_small _) (pack_small _) (pack_small _) (pack_small _) hd
    (fun i j=>congrFun (congrFun e i) j)

#print axioms generate
end
end Torus.Chord
