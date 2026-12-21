#!/bin/sh
# Downloads MNIST (PyTorch's S3 mirror of the original IDX files) into data/mnist/
# and decompresses them. ~10 MB. The .gz files are left in place.
# Only the training engine needs this; the bench and the model section do not.
set -e
mkdir -p "$(dirname "$0")/data/mnist"
cd "$(dirname "$0")/data/mnist"
for f in train-images-idx3-ubyte train-labels-idx1-ubyte t10k-images-idx3-ubyte t10k-labels-idx1-ubyte; do
  if [ ! -f "$f" ]; then
    curl -sSO "https://ossci-datasets.s3.amazonaws.com/mnist/$f.gz"
    gunzip -f "$f.gz"
  fi
done
echo "MNIST ready in $(pwd)"
