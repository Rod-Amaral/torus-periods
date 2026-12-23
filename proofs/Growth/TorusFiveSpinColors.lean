import TorusFiveSpinLinked
namespace Torus.Mirror.Spin
open Finset
open scoped Classical
noncomputable section
variable {p a b k t n m d u e : ℕ} [Fact p.Prime]
local notation "F" => ZMod p
variable {S T V W : Finset (ZMod p)} {x y z : ZMod p} {f g h : ZMod p→ZMod p}

def ClosedColors (f g:F→F) (A B:F→Fin d) :=
  ∀t∈regular f g,∀x∈regular f g,t≠x→A t=A x→
    ∀v∈regular f g,det (t,f t) (x,f x) (v,g v)=0→ B v=A t

def classOf (f g:F→F) (A:F→Fin d) (i:Fin d) := (regular f g).filter (fun x=>A x=i)

theorem ClosedColors.link {A B:F→Fin d} (l:ClosedColors f g A B) (i:Fin d) :
    Linked f g (classOf f g A i) (classOf g f B i) := by
  refine ⟨filter_subset _ _,?_,?_⟩
  · rw [symm_regular f g];exact filter_subset _ _
  intro t ht x hx n v hv h
  obtain ⟨a,u⟩:=mem_filter.mp ht
  obtain ⟨b,w⟩:=mem_filter.mp hx
  exact mem_filter.mpr ⟨(symm_regular f g) ▸ hv,(l t a x b n (u.trans w.symm) v hv h).trans u⟩

theorem common (hd:0<d) (big:threshold (2*d)≤p) (hf:Arc (Parabola.graph f))
    (hg:Arc (Parabola.graph g)) (ne:f≠g) {A B:F→Fin d}
    (l:ClosedColors f g A B) (r:ClosedColors g f B A) :
    ∃i:Fin d,∀x∈regular f g,A x=i ∧ B x=i := by
  have hp:8<p:=by nlinarith [(threshold_simple (by omega:0<2*d)).trans big]
  obtain ⟨D,a⟩:=chart (by omega) hf hg
  obtain ⟨E,b⟩:=chart (by omega) hg hf
  let _:NeZero d:=⟨hd.ne'⟩
  have sz:=a.size ne
  obtain ⟨i,_,top⟩:=exists_max_image univ (fun j=> (classOf f g A j).card) univ_nonempty
  have v:=sum_le_sum top
  unfold classOf at v
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun i _=>mem_univ _),
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at v
  have w:p≤2*d*(classOf f g A i).card:=by
    unfold classOf;rw [mul_assoc];omega
  obtain ⟨j,k⟩:=connected a b ne (l.link i) (r.link i) (by omega) big w
  exact ⟨i,fun x hx=>⟨(mem_filter.mp (j hx)).2,(mem_filter.mp (k hx)).2⟩⟩

#print axioms common
end
end Torus.Mirror.Spin
