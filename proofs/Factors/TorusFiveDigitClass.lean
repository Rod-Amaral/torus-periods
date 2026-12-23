import TorusFiveDigitSplit
namespace Torus.TwoRows
open Finset
open scoped Classical
variable {p b d h : ℕ} [Fact p.Prime] {I : Type} {f : I → Point} {A B C : Point}
local notation "F" => ZMod p
variable {i j k:I} {u v:ZMod p}

theorem join (lt:d+1<b) (pre:common (p^d) f) (g:forked p (p^d) f u v)
    (left:partCap p b d f u) (right:partCap p b d f v) : Cap p (p^b) f := by
  intro i j k ij ik jk L
  obtain ⟨s,t⟩ := through_rows (by omega : d<b) pre g ij ik jk L
  have inside (w:ZMod p) (e:digit p (p^d) (f i)=w) (safe:partCap p b d f w) : False := by
    let G (i:{r // digit p (p^d) (f r)=w}) := f i
    have H := (cut_cap (f:=G) lt (also_common pre)).mpr safe
    exact H ⟨i,e⟩ ⟨j,s.symm.trans e⟩ ⟨k,t.symm.trans e⟩
      (fun a => ij (congrArg Subtype.val a)) (fun a => ik (congrArg Subtype.val a))
      (fun a => jk (congrArg Subtype.val a)) L
  rcases g.2.1 i with h|h
  · exact inside u h left
  exact inside v h right

theorem classification [Fintype I] (odd:2<p) (big:p+1<Fintype.card I) :
    Cap p (p^b) f ↔ ∃ (d:ℕ) (u v:ZMod p), d+2≤b ∧ common (p^d) f ∧
      forked p (p^d) f u v ∧ partCap p b d f u ∧ partCap p b d f v := by
  constructor
  · intro h
    obtain ⟨d,lt,pre,u,v,g⟩ := branches odd big h
    exact ⟨d,u,v,lt,pre,g,restrict_cap lt pre h u,restrict_cap lt pre h v⟩
  rintro ⟨d,u,v,lt,pre,g,a,c⟩
  exact join lt pre g a c

theorem complete [Fintype I] (all:Fintype.card I=2*p) (g:forked p d f u v)
    (x w:ZMod p) (hw:w=u ∨ w=v) :
    ∃! i, col p (f i)=x ∧ digit p d (f i)=w := by
  let code (i:I) := (col p (f i),decide (digit p d (f i)=u))
  have inj : Function.Injective code := by
    intro i j eq
    have e : decide (digit p d (f i)=u)=decide (digit p d (f j)=u) := congrArg Prod.snd eq
    have r := g.2.1 i
    have s := g.2.1 j
    have t := g.1
    exact g.2.2 i j (by grind) (congrArg Prod.fst eq)
  have size : Fintype.card I=Fintype.card (F × Bool) := by
    rw [all,Fintype.card_prod,ZMod.card,Fintype.card_bool,mul_comm]
  have sur := (Fintype.bijective_iff_injective_and_card code).mpr ⟨inj,size⟩
  obtain ⟨i,hi⟩ := sur.2 (x,decide (w=u))
  have e : decide (digit p d (f i)=u)=decide (w=u) := congrArg Prod.snd hi
  have r := g.2.1 i
  have t := g.1
  have he : digit p d (f i)=w := by grind
  have hx : col p (f i)=x := congrArg Prod.fst hi
  refine ⟨i,⟨hx,he⟩,?_⟩
  intro j hj
  exact g.2.2 j i (hj.2.trans he.symm) (hj.1.trans hx.symm)

#print axioms classification
#print axioms complete
end Torus.TwoRows
