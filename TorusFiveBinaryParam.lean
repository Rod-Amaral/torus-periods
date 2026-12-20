import TorusFiveBinaryVectors

/-! Parametrizations with a prescribed point at infinity. -/
namespace Torus.BinaryCases.Geo
open Finset
variable {p : ℕ}

structure Trace (S : Finset (XY p)) (O : XY p) (F : Frame p) (C : ZMod p → V p) where
  pt : ZMod p → XY p
  mem : ∀ t, pt t ∈ S
  away : ∀ t, pt t ≠ O
  cover : ∀ x ∈ S, x ≠ O → ∃ t, pt t = x
  rep : ∀ t, Ray (F (pt t)) (C t)

structure Axes (S : Finset (XY p)) (O : XY p) where
  F : Frame p
  span : Spans F
  forms : ∀ a : V p, Form (fun x => dot a (F x))
  zeroW : (F O).1 = 0
  zeroX : (F O).2.1 = 0
  nzY : (F O).2.2 ≠ 0
  curve : Trace S O F mono

variable {S : Finset (XY p)} {O : XY p}

theorem form_dot (W X Y : XY p → ZMod p) (hW : Form W) (hX : Form X) (hY : Form Y)
    (a : V p) : Form (fun x => dot a (W x,X x,Y x)) := by
  obtain ⟨i,j,k,w⟩ := hW
  obtain ⟨l,m,n,z⟩ := hX
  obtain ⟨r,s,t,y⟩ := hY
  refine ⟨dot a (i,l,r),dot a (j,m,s),dot a (k,n,t),fun x => ?_⟩
  dsimp only
  rw [w,z,y]
  unfold dot
  ring

theorem axes (hp : p.Prime) (ho : 2 < p)
    (arc : Arc S) (card : S.card = p+1) (mem : O ∈ S) : Nonempty (Axes S O) := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨T⟩ := tangents (d:=1) hp ho arc (by omega) (by omega)
  obtain ⟨C,o,w,x,y,hw,hx,hy⟩ := chart_forms hp ho arc card T O mem
  subst O
  let t (i : ↥(S.erase C.O)) := C.param i.val
  have tinj : Function.Injective t := by
    intro i j eq
    obtain ⟨io,hi⟩ := mem_erase.mp i.property
    obtain ⟨jo,hj⟩ := mem_erase.mp j.property
    exact Subtype.ext (C.inj i.val hi io j.val hj jo eq)
  have bij : Function.Bijective t := by
    refine (Fintype.bijective_iff_injective_and_card t).mpr ⟨tinj,?_⟩
    rw [Fintype.card_coe,card_erase_of_mem C.mem,card,ZMod.card,Nat.add_sub_cancel]
  let e := (Equiv.ofBijective t bij).symm
  have yes (u) := mem_erase.mp (e u).property
  refine ⟨⟨fun z => (C.W z,C.X z,C.Y z),?_,form_dot _ _ _ hw hx hy,w,x,y,
    ⟨fun u => (e u).val,fun u => (yes u).2,fun u => (yes u).1,?_,?_⟩⟩⟩
  · intro f hf
    obtain ⟨a,b,c,h⟩ := C.span f hf
    exact ⟨(a,b,c),h⟩
  · intro z hz ne
    obtain ⟨u,h⟩ := e.surjective ⟨z,mem_erase.mpr ⟨ne,hz⟩⟩
    exact ⟨u,congrArg Subtype.val h⟩
  · intro u
    obtain ⟨no,inside⟩ := yes u
    have hu : C.param (e u).val = u := (Equiv.ofBijective t bij).apply_symm_apply _
    exact ⟨C.W (e u).val,C.nz _ inside no,by
      simp only [mono,sm,mul_one,C.valX _ inside no,C.valY _ inside no,hu]⟩

#print axioms axes
end Torus.BinaryCases.Geo
