//! Equality used by the planner, recovery, archive and freshness decisions.
#![allow(unexpected_cfgs)]
use vstd::prelude::*;

verus! {
pub fn exec_same_text(left: &str, right: &str) -> (result: bool)
    ensures result == (left@ == right@),
{
    left == right
}
}
