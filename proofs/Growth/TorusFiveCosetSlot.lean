import TorusFiveCosetGroup
import TorusFiveBraidFactor
namespace Torus.Dyadic
open Pencil Torus.Tree Digits
variable {a b d n t s x y k j m r:ℕ} {z u:ℕ→ℤ} {i l q:ZMod 2}

def box (a:ℕ) (P:Point) : Cell a :=
  (Relations.red (by positivity) P.1, Relations.red (by positivity) P.2)

def key (a:ℕ) (P:Point) : Slot a := slot (box a P)
def high (a:ℕ) (P:Point) : ZMod (2^(2*a-1)) := P.2

theorem box_x (a:ℕ) (P:Point) :
    (reprPoint (box a P)).1≡P.1 [ZMOD (2^a:ℕ)] :=
  Relations.red_eq (by positivity) P.1

theorem box_y (a:ℕ) (P:Point) :
    (reprPoint (box a P)).2≡P.2 [ZMOD (2^(2*a-1):ℕ)] :=
  Relations.red_eq (by positivity) P.2

theorem locate {f:Fin (2*2^a)→Point} (ha:0<a) (h:Cap (2^a) (2^(2*a-1)) f) :
    Function.Bijective (key a ∘ f) ∧ ∃ w:Word a, IsWord w ∧
      ∀ i, w (key a (f i))=high a (f i) := by
  let g:=box a ∘ f
  have cap:Cap (2^a) (2^(2*a-1)) (reprPoint ∘ g):=by
    intro i j k ij ik jk L
    exact h i j k ij ik jk (line_congr (box_x a _) (box_y a _) (box_x a _) (box_y a _)
      (box_x a _) (box_y a _) L)
  have bij:=slot_bij ha cap
  let e:=Equiv.ofBijective _ bij
  let B:Frame a:=⟨g,cap,e.symm,e.apply_symm_apply⟩
  refine ⟨bij,word (B.layers ha),⟨_,rfl⟩,?_⟩
  intro i
  have val:=B.reconstruct ha (e i)
  have eq:B.loc (e i)=i := e.symm_apply_apply _
  rw [eq] at val
  change (↑(raw (B.layers ha) (e i)).2:ZMod (2^(2*a-1)))=↑(f i).2
  rw [←cell_repr ha,val]
  exact (ZMod.intCast_eq_intCast_iff ..).mpr (box_y a (f i))

theorem fit {ι:Type} {f:ι→Point} (ha:0<a) (h:Function.Injective (key a ∘ f))
    {w:Word a} (hw:IsWord w) (g:∀ i,w (key a (f i))=high a (f i)) :
    Cap (2^a) (2^(2*a-1)) f:=by
  obtain ⟨P,rfl⟩:=hw
  intro i j k ij ik jk L
  have hY (i) : (f i).2≡(raw P (key a (f i))).2 [ZMOD (2^(2*a-1):ℕ)] :=
    (ZMod.intCast_eq_intCast_iff ..).mp (g i).symm
  exact raw_cap ha P _ _ _ (h.ne ij) (h.ne ik) (h.ne jk)
    (line_congr (box_x a _).symm (hY i) (box_x a _).symm (hY j) (box_x a _).symm (hY k) L)

#print axioms locate
#print axioms fit
end Torus.Dyadic
